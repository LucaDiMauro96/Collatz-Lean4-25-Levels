import Mathlib

set_option warningAsError true
set_option autoImplicit false

/-!
# Independent audit of Level 5 frontier statements

This file contains only elementary proved facts and countermodels.  It does not
assert finite-prefix rigidity, Lyapunov descent, cycle exclusion, boundedness,
or the Collatz conjecture for the actual accelerated Collatz map.

The countermodel in the last section uses the actual ordinary-binary Cesàro
frequency on natural images.  That frequency is proved to tend to zero, while
positive-cycle exclusion holds vacuously for a strictly increasing dynamics.
It is not represented as a model of the actual Level 4 coherent 2-adic
hypothesis.  Its purpose is to show that these two kinds of information have
no generic projection to accelerated-orbit finite-prefix rigidity.
-/

namespace CollatzFrontierAudit

open Filter Function
open scoped Topology BigOperators

/-- The accelerated map used in the boundary tests. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Time zero is the initial value. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-! ## Bit-length and binary-window boundaries -/

/-- The even formula includes zero, with truncated subtraction on naturals. -/
theorem size_step_zero : Nat.size (acceleratedStep 0) = Nat.size 0 - 1 := by
  decide

/-- `n = 1` is an equality overflow case: `3*n+1 = 2^(L+1)`. -/
theorem size_step_one_boundary :
    Nat.size 1 = 1 ∧ Nat.size (acceleratedStep 1) = 2 ∧
      3 * 1 + 1 = 2 ^ (1 + 1) := by
  decide

/-- At `n = 5`, overflow is detected by `≤`, not by strict `<`. -/
theorem overflow_threshold_must_be_nonstrict :
    Nat.size 5 = 3 ∧ Nat.size (acceleratedStep 5) = 4 ∧
      3 * 5 + 1 = 2 ^ (3 + 1) ∧ ¬ 2 ^ (3 + 1) < 3 * 5 + 1 := by
  decide

/-- Further requested exact tests: no overflow at `9`, overflow at `3`. -/
theorem requested_size_tests :
    Nat.size (acceleratedStep 3) = 3 ∧
      2 ^ (Nat.size 3 + 1) ≤ 3 * 3 + 1 ∧
      Nat.size (acceleratedStep 9) = Nat.size 9 ∧
      3 * 9 + 1 < 2 ^ (Nat.size 9 + 1) := by
  decide

/-- A power-of-two upper endpoint is not covered by `Nat.size n ≤ L`. -/
theorem size_power_two_not_le_exponent (L : ℕ) : ¬ Nat.size (2 ^ L) ≤ L := by
  rw [Nat.size_pow]
  omega

/-- The corresponding binary window cannot stop before index `L`. -/
theorem power_two_has_bit_at_exponent (L : ℕ) : (2 ^ L).testBit L = true :=
  Nat.testBit_two_pow_self

/-- Even at `n = 1`, the window `L-1 ≤ j` would wrongly erase the units bit. -/
theorem one_shows_L_sub_one_window_is_too_short :
    Nat.size 1 = 1 ∧ Nat.testBit 1 (1 - 1) = true := by
  decide

/-- No positive odd number has the zero bit-length. -/
theorem odd_size_ne_zero {n : ℕ} (hn : n % 2 = 1) : Nat.size n ≠ 0 := by
  intro hsize
  have hzero : n = 0 := Nat.size_eq_zero.mp hsize
  subst n
  norm_num at hn

/-- The zero binary support is empty, so the `L = 0` window is valid. -/
theorem zero_testBit_window (j : ℕ) : Nat.testBit 0 j = false := by
  simp

/-! ## The pigeonhole off-by-one boundary -/

/-- The successor map on `{0, ..., B}`, wrapping at the upper endpoint. -/
def cappedSucc (B n : ℕ) : ℕ := if n < B then n + 1 else 0

theorem cappedSucc_le {B n : ℕ} (hn : n ≤ B) : cappedSucc B n ≤ B := by
  unfold cappedSucc
  split_ifs <;> omega

theorem cappedSucc_iterate_le (B k : ℕ) : (cappedSucc B)^[k] 0 ≤ B := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact cappedSucc_le ih

/-- Before wrapping, the capped successor orbit is just the time index. -/
theorem cappedSucc_iterate_of_le {B k : ℕ} (hk : k ≤ B) :
    (cappedSucc B)^[k] 0 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k ≤ B := by omega
      rw [Function.iterate_succ_apply', ih hk']
      simp [cappedSucc, show k < B by omega]

/-- With the non-strict bound `orbit ≤ 2^L`, the first `2^L+1` values can all
be distinct.  Thus the strict bound `orbit < 2^L` is essential when only
`2^L+1` iterates are mapped into `Fin (2^L)`. -/
theorem weak_power_bound_has_no_forced_prefix_repeat (L : ℕ) :
    (∀ k : ℕ, (cappedSucc (2 ^ L))^[k] 0 ≤ 2 ^ L) ∧
      (∀ i j : ℕ, i < 2 ^ L + 1 → j < 2 ^ L + 1 →
        (cappedSucc (2 ^ L))^[i] 0 = (cappedSucc (2 ^ L))^[j] 0 → i = j) := by
  constructor
  · exact cappedSucc_iterate_le (2 ^ L)
  · intro i j hi hj heq
    have hi' : i ≤ 2 ^ L := by omega
    have hj' : j ≤ 2 ^ L := by omega
    rw [cappedSucc_iterate_of_le hi', cappedSucc_iterate_of_le hj'] at heq
    exact heq

/-! ## Zero must be excluded from strong cycle quantifiers -/

/-- Zero is a positive-period point of the actual accelerated map. -/
theorem accelerated_zero_has_positive_period :
    ∃ p : ℕ, 0 < p ∧ acceleratedStep^[p] 0 = 0 := by
  exact ⟨1, by norm_num, by decide⟩

/-- Cycle exclusion over all naturals, without a positivity restriction. -/
def AllPeriodicPointsTrivial (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, (∃ p : ℕ, 0 < p ∧ T^[p] x = x) → x = 1 ∨ x = 2

/-- The unrestricted cycle-exclusion strengthening is false at zero. -/
theorem all_natural_cycle_exclusion_is_false :
    ¬ AllPeriodicPointsTrivial acceleratedStep := by
  intro h
  rcases h 0 accelerated_zero_has_positive_period with h0 | h0 <;> norm_num at h0

/-! ## Affine membership alone supplies no height rank -/

/-- Membership in the scalar affine cycle equation `Λ*n = C`. -/
def AffineMembership (k S C n : ℕ) : Prop :=
  ((2 : ℤ) ^ k - 3 ^ S) * (n : ℤ) = (C : ℤ)

/-- Positive scalar affine data, including both positivity side conditions. -/
def PositiveAffineMembership (k S C n : ℕ) : Prop :=
  0 < n ∧ 0 < S ∧ 0 < (2 : ℤ) ^ k - 3 ^ S ∧ AffineMembership k S C n

/-- For fixed `k = 2`, `S = 1`, every natural height occurs when the correction
is unconstrained: take `Λ = 1` and `C = n`.  This is a countermodel to deriving
a rank from scalar affine/divisibility data alone, not an actual Collatz cycle.
-/
theorem affine_membership_has_arbitrary_height (L : ℕ) :
    ∃ n C : ℕ, PositiveAffineMembership 2 1 C n ∧ 2 ^ L ≤ n := by
  refine ⟨2 ^ L, 2 ^ L, ⟨by positivity, by norm_num, by norm_num, ?_⟩, le_rfl⟩
  norm_num [AffineMembership]

/-- Consequently there is no bound `n < 2^L` depending only on `(k,S)` for
unconstrained positive scalar affine membership. -/
theorem no_uniform_rank_from_affine_membership :
    ¬ ∃ L : ℕ, ∀ n C : ℕ, PositiveAffineMembership 2 1 C n → n < 2 ^ L := by
  rintro ⟨L, hL⟩
  obtain ⟨n, C, hmem, hn⟩ := affine_membership_has_arbitrary_height L
  exact (not_lt_of_ge hn) (hL n C hmem)

/-! ## Legacy binary carry does not generically supply accelerated rigidity -/

/-- Positive-cycle exclusion for a deterministic natural map. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, (0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x) → x = 1 ∨ x = 2

/-- The two informational components in a legacy-carry-shaped hypothesis.
`binaryHigh` is an ordinary-binary predicate, not accelerated parity. -/
def LegacyCarryShape (binaryHigh : ℕ → Prop) (T : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 0 < n → ¬ binaryHigh n) ∧ OnlyTrivialPositiveCycles T

/-- Number of odd accelerated-orbit values in the first `N` places. -/
def oddCount (T : ℕ → ℕ) (n N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if (T^[k] n) % 2 = 1 then 1 else 0

/-- The finite accelerated-parity Cesàro mean. -/
noncomputable def cesaroMean (T : ℕ → ℕ) (n N : ℕ) : ℝ :=
  (oddCount T n N : ℝ) / (N : ℝ)

/-- The critical logarithmic threshold. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

theorem thetaCrit_pos : 0 < thetaCrit := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- Ordinary binary streams, distinct from accelerated-orbit parity. -/
abbrev BinaryProgram := ℕ → Bool

def binaryProgram (n : ℕ) : BinaryProgram := fun k => n.testBit k

def BinaryFinitary (ω : BinaryProgram) : Prop :=
  ∃ L : ℕ, ∀ k : ℕ, L ≤ k → ω k = false

def binaryTrueCount (ω : BinaryProgram) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if ω k = true then 1 else 0

noncomputable def binaryFrequency (ω : BinaryProgram) (N : ℕ) : ℝ :=
  (binaryTrueCount ω N : ℝ) / (N : ℝ)

/-- The legacy high-tail predicate on a natural ordinary-binary image. -/
def HighBinaryFrequency (n : ℕ) : Prop :=
  thetaCrit ≤ liminf (binaryFrequency (binaryProgram n)) atTop

theorem binaryProgram_finitary (n : ℕ) : BinaryFinitary (binaryProgram n) := by
  refine ⟨Nat.size n, fun k hk => ?_⟩
  apply Nat.testBit_eq_false_of_lt
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by omega) hk)

theorem binaryTrueCount_eq_of_tail_false {ω : BinaryProgram} {L M : ℕ}
    (hLM : L ≤ M) (hbound : ∀ k : ℕ, L ≤ k → ω k = false) :
    binaryTrueCount ω M = binaryTrueCount ω L := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hLM)
  intro k _hkM hkL
  have hLk : L ≤ k := Nat.le_of_not_gt (by simpa using hkL)
  rw [hbound k hLk]
  simp

theorem binaryTrueCount_eventually_constant {ω : BinaryProgram}
    (hω : BinaryFinitary ω) :
    ∃ C : ℕ, (fun M : ℕ => binaryTrueCount ω M) =ᶠ[atTop] fun _ => C := by
  obtain ⟨L, hL⟩ := hω
  refine ⟨binaryTrueCount ω L, ?_⟩
  filter_upwards [eventually_ge_atTop L] with M hM
  exact binaryTrueCount_eq_of_tail_false hM hL

theorem binaryFrequency_eventually_eq {ω : BinaryProgram} (hω : BinaryFinitary ω) :
    ∃ C : ℝ, (fun N : ℕ => C / (N : ℝ)) =ᶠ[atTop] binaryFrequency ω := by
  obtain ⟨C, hC⟩ := binaryTrueCount_eventually_constant hω
  refine ⟨(C : ℝ), ?_⟩
  filter_upwards [hC] with M hM
  rw [binaryFrequency, hM]

/-- Every finitary ordinary-binary frequency tends to zero. -/
theorem tendsto_binaryFrequency_of_finitary {ω : BinaryProgram}
    (hω : BinaryFinitary ω) : Tendsto (binaryFrequency ω) atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := binaryFrequency_eventually_eq hω
  exact (tendsto_const_div_atTop_nhds_zero_nat C).congr' hC

/-- In particular every natural image has zero ordinary-binary liminf and is
not high-frequency at the strictly positive critical threshold. -/
theorem not_highBinaryFrequency (n : ℕ) : ¬ HighBinaryFrequency n := by
  rw [HighBinaryFrequency, (tendsto_binaryFrequency_of_finitary
    (binaryProgram_finitary n)).liminf_eq]
  exact not_le_of_gt thetaCrit_pos

/-- Natural-image form of the legacy carry information for a dynamics `T`. -/
def LegacyNaturalCarry (T : ℕ → ℕ) : Prop :=
  LegacyCarryShape HighBinaryFrequency T

/-- The Level 3/4 low upper-frequency predicate. -/
def HasOddFrequencyLimSupBelow (T : ℕ → ℕ) (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean T n N) atTop < θ

/-- Finite-prefix rigidity for a deterministic map. -/
def AcceleratedRigidity (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow T n thetaCrit

/-- A strictly increasing map all of whose positive iterates preserve oddness. -/
def oddStep (n : ℕ) : ℕ := 2 * n + 1

theorem le_iterate_of_lt_step {T : ℕ → ℕ} (hT : ∀ n, n < T n) (n k : ℕ) :
    n + k ≤ T^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hnext := hT (T^[k] n)
      omega

theorem no_positive_period_of_lt_step {T : ℕ → ℕ} (hT : ∀ n, n < T n)
    {n p : ℕ} (hp : 0 < p) (hper : T^[p] n = n) : False := by
  have hle := le_iterate_of_lt_step hT n p
  rw [hper] at hle
  omega

/-- The countermodel has no positive periodic point at all. -/
theorem oddStep_onlyTrivialPositiveCycles : OnlyTrivialPositiveCycles oddStep := by
  intro x hx
  obtain ⟨_hxpos, p, hp, hper⟩ := hx
  exact (no_positive_period_of_lt_step (fun n => by unfold oddStep; omega) hp hper).elim

/-- Actual natural-image legacy binary information and cycle exclusion both
hold for this model.  The first conjunct is the proved zero-frequency fact;
the second is vacuous because the dynamics is strictly increasing. -/
theorem oddStep_legacyNaturalCarry : LegacyNaturalCarry oddStep := by
  exact ⟨fun n _ => not_highBinaryFrequency n, oddStep_onlyTrivialPositiveCycles⟩

theorem oddStep_preserves_odd {n : ℕ} (hn : n % 2 = 1) : oddStep n % 2 = 1 := by
  unfold oddStep
  omega

theorem oddStep_iterate_odd {n : ℕ} (hn : n % 2 = 1) (k : ℕ) :
    (oddStep^[k] n) % 2 = 1 := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact oddStep_preserves_odd ih

theorem oddStep_oddCount {n : ℕ} (hn : n % 2 = 1) (N : ℕ) :
    oddCount oddStep n N = N := by
  unfold oddCount
  simp [oddStep_iterate_odd hn]

theorem oddStep_cesaroMean {n N : ℕ} (hn : n % 2 = 1) (hN : 0 < N) :
    cesaroMean oddStep n N = 1 := by
  unfold cesaroMean
  rw [oddStep_oddCount hn]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  exact div_self hN0

theorem oddStep_cesaroMean_tendsto {n : ℕ} (hn : n % 2 = 1) :
    Tendsto (fun N => cesaroMean oddStep n N) atTop (nhds 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (oddStep_cesaroMean hn hN).symm

/-- Every initially odd `oddStep` orbit has upper odd frequency exactly one. -/
theorem oddStep_limsup {n : ℕ} (hn : n % 2 = 1) :
    limsup (fun N => cesaroMean oddStep n N) atTop = 1 :=
  (oddStep_cesaroMean_tendsto hn).limsup_eq

theorem thetaCrit_lt_one : thetaCrit < 1 := by
  rw [thetaCrit, div_lt_one (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Hence this legacy-carry-shaped model does not satisfy accelerated rigidity. -/
theorem oddStep_not_acceleratedRigidity : ¬ AcceleratedRigidity oddStep := by
  intro hR
  have h := hR 3 (by norm_num)
  rw [HasOddFrequencyLimSupBelow, oddStep_limsup (by norm_num : 3 % 2 = 1)] at h
  linarith [thetaCrit_lt_one]

/-- The exact non-reduction on natural binary images: zero ordinary-binary
frequency and vacuous positive-cycle exclusion coexist with upper accelerated
frequency one, hence without finite-prefix rigidity. -/
theorem legacy_natural_carry_does_not_imply_accelerated_rigidity :
    LegacyNaturalCarry oddStep ∧ ¬ AcceleratedRigidity oddStep :=
  ⟨oddStep_legacyNaturalCarry, oddStep_not_acceleratedRigidity⟩

/-- Corrected interface: accelerated rigidity must be inserted explicitly into
a refined carry package; it is not recovered from the legacy conjuncts. -/
def RefinedNaturalCarry (T : ℕ → ℕ) : Prop :=
  LegacyNaturalCarry T ∧ AcceleratedRigidity T

theorem rigidity_of_refinedNaturalCarry {T : ℕ → ℕ}
    (h : RefinedNaturalCarry T) : AcceleratedRigidity T := h.2

end CollatzFrontierAudit

#print axioms CollatzFrontierAudit.size_step_zero
#print axioms CollatzFrontierAudit.size_step_one_boundary
#print axioms CollatzFrontierAudit.overflow_threshold_must_be_nonstrict
#print axioms CollatzFrontierAudit.requested_size_tests
#print axioms CollatzFrontierAudit.size_power_two_not_le_exponent
#print axioms CollatzFrontierAudit.power_two_has_bit_at_exponent
#print axioms CollatzFrontierAudit.one_shows_L_sub_one_window_is_too_short
#print axioms CollatzFrontierAudit.odd_size_ne_zero
#print axioms CollatzFrontierAudit.zero_testBit_window
#print axioms CollatzFrontierAudit.cappedSucc_iterate_le
#print axioms CollatzFrontierAudit.cappedSucc_iterate_of_le
#print axioms CollatzFrontierAudit.weak_power_bound_has_no_forced_prefix_repeat
#print axioms CollatzFrontierAudit.accelerated_zero_has_positive_period
#print axioms CollatzFrontierAudit.all_natural_cycle_exclusion_is_false
#print axioms CollatzFrontierAudit.affine_membership_has_arbitrary_height
#print axioms CollatzFrontierAudit.no_uniform_rank_from_affine_membership
#print axioms CollatzFrontierAudit.tendsto_binaryFrequency_of_finitary
#print axioms CollatzFrontierAudit.not_highBinaryFrequency
#print axioms CollatzFrontierAudit.oddStep_onlyTrivialPositiveCycles
#print axioms CollatzFrontierAudit.oddStep_legacyNaturalCarry
#print axioms CollatzFrontierAudit.oddStep_limsup
#print axioms CollatzFrontierAudit.thetaCrit_lt_one
#print axioms CollatzFrontierAudit.oddStep_not_acceleratedRigidity
#print axioms CollatzFrontierAudit.legacy_natural_carry_does_not_imply_accelerated_rigidity
#print axioms CollatzFrontierAudit.rigidity_of_refinedNaturalCarry
