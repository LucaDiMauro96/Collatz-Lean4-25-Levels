import Level67Architecture

/-!
# Refined carry obstruction and exact frontier reductions

This integration keeps the unique interfaces and countermodels from direction C
and reuses the already verified Level 6 deterministic closure.
-/

namespace CollatzFrontierReduction

open Filter Function
open scoped Topology BigOperators


def oddCountOn (T : ℕ → ℕ) (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (T^[k] n) = true then 1 else 0

/-- The finite Cesàro mean for an arbitrary deterministic orbit. -/
noncomputable def cesaroMeanOn (T : ℕ → ℕ) (n : ℕ) (N : ℕ) : ℝ :=
  (oddCountOn T n N : ℝ) / (N : ℝ)

def HasOddFrequencyLimSupBelowOn (T : ℕ → ℕ) (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMeanOn T n N) atTop < θ

def HasPositiveTimeDescent (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ T^[N] n < n

def NontrivialPositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  PositivePeriodicPoint T x ∧ x ≠ 1 ∧ x ≠ 2

theorem onlyTrivialPositiveCycles_iff_no_nontrivial (T : ℕ → ℕ) :
    OnlyTrivialPositiveCycles T ↔ ∀ x : ℕ, ¬ NontrivialPositivePeriodicPoint T x := by
  constructor
  · intro h x hx
    rcases h x hx.1 with hx1 | hx2
    · exact hx.2.1 hx1
    · exact hx.2.2 hx2
  · intro h x hx
    by_cases hx1 : x = 1
    · exact Or.inl hx1
    by_cases hx2 : x = 2
    · exact Or.inr hx2
    exact (h x ⟨hx, hx1, hx2⟩).elim

/-! ## The refined carry interface and its exact projections -/

/-- The refined obstruction explicitly combines accelerated odd **limsup**
control with positive-cycle exclusion. Its first field is not about ordinary
binary digits and its second field is not a frequency statement. -/
structure RefinedFinitaryCarryObstruction : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit
  onlyTrivialCycles : OnlyTrivialPositiveCycles acceleratedStep

/-- The refined obstruction is exactly rigidity together with cycle exclusion. -/
theorem refinedCarry_iff_rigidity_and_cycles :
    RefinedFinitaryCarryObstruction ↔
      DiophantineFinitePrefixRigidity ∧ OnlyTrivialPositiveCycles acceleratedStep := by
  constructor
  · intro h
    exact ⟨⟨h.below_threshold⟩, h.onlyTrivialCycles⟩
  · rintro ⟨hR, hC⟩
    exact { below_threshold := hR.below_threshold, onlyTrivialCycles := hC }

/-- First projection of the refined obstruction. -/
theorem refinedCarry_rigidity_projection
    (hF : RefinedFinitaryCarryObstruction) : DiophantineFinitePrefixRigidity :=
  ⟨hF.below_threshold⟩

/-- Second projection of the refined obstruction. -/
theorem refinedCarry_cycle_projection
    (hF : RefinedFinitaryCarryObstruction) :
    OnlyTrivialPositiveCycles acceleratedStep :=
  hF.onlyTrivialCycles

/-- The two fields can be injected separately into the refined interface. -/
theorem refinedCarry_of_rigidity_and_cycles
    (hR : DiophantineFinitePrefixRigidity)
    (hC : OnlyTrivialPositiveCycles acceleratedStep) :
    RefinedFinitaryCarryObstruction :=
  refinedCarry_iff_rigidity_and_cycles.mpr ⟨hR, hC⟩

/-- The refined obstruction is also exactly rigidity together with the
absence of nontrivial positive periodic points. -/
theorem refinedCarry_iff_rigidity_and_no_nontrivial_cycles :
    RefinedFinitaryCarryObstruction ↔
      DiophantineFinitePrefixRigidity ∧
        ∀ x : ℕ, ¬ NontrivialPositivePeriodicPoint acceleratedStep x := by
  rw [refinedCarry_iff_rigidity_and_cycles,
    onlyTrivialPositiveCycles_iff_no_nontrivial]

/-- The packaged remaining input: refined carry control plus the separate
Lyapunov implication. -/
structure RefinedCarryLyapunovInput : Prop where
  refinedCarry : RefinedFinitaryCarryObstruction
  lyapunovDescent : LyapunovDescentHypothesis

/-- Packaging the two inputs is logically inert. -/
theorem refinedCarry_and_lyapunov_iff_input :
    RefinedFinitaryCarryObstruction ∧ LyapunovDescentHypothesis ↔
      RefinedCarryLyapunovInput := by
  constructor
  · rintro ⟨hF, hD⟩
    exact ⟨hF, hD⟩
  · intro h
    exact ⟨h.refinedCarry, h.lyapunovDescent⟩

/-- The missing implication, isolated explicitly rather than asserted. -/
def RefinedCarryDescentBridge : Prop :=
  RefinedFinitaryCarryObstruction → LyapunovDescentHypothesis

/-- The same two-field interface for arbitrary deterministic dynamics. -/
def RefinedFinitaryCarryObstructionOn (T : ℕ → ℕ) (θ : ℝ) : Prop :=
  (∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelowOn T n θ) ∧
    OnlyTrivialPositiveCycles T

/-- The Lyapunov implication for arbitrary deterministic dynamics. -/
def LyapunovDescentHypothesisOn (T : ℕ → ℕ) (θ : ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelowOn T n θ →
    HasPositiveTimeDescent T n

/-- The generic refined interface specializes to the accelerated interface. -/
theorem refinedCarryOn_accelerated_iff :
    RefinedFinitaryCarryObstructionOn acceleratedStep thetaCrit ↔
      RefinedFinitaryCarryObstruction := by
  constructor
  · rintro ⟨hlow, hcycle⟩
    exact ⟨hlow, hcycle⟩
  · intro h
    exact ⟨h.below_threshold, h.onlyTrivialCycles⟩

/-- The generic Lyapunov interface is definitionally the accelerated one. -/
theorem lyapunovOn_accelerated_iff :
    LyapunovDescentHypothesisOn acceleratedStep thetaCrit ↔
      LyapunovDescentHypothesis := Iff.rfl


/-- The refined carry/Lyapunov package is exactly the Level 6 package. -/
theorem refinedCarryLyapunovInput_iff_level6 :
    RefinedCarryLyapunovInput ↔ Level6 := by
  constructor
  · intro h
    exact ⟨refinedCarry_rigidity_projection h.refinedCarry,
      refinedCarry_cycle_projection h.refinedCarry, h.lyapunovDescent⟩
  · intro h
    exact ⟨⟨h.finitePrefixRigidity.below_threshold, h.positiveCycleExclusion⟩,
      h.lyapunovDescent⟩

/-- Refined carry supplies the premise of Lyapunov, not Lyapunov itself. -/
theorem strictDescent_of_refinedCarry_and_lyapunov
    (hF : RefinedFinitaryCarryObstruction)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 1 < n → HasPositiveTimeDescent acceleratedStep n := by
  intro n hn
  obtain ⟨N, hN, hdesc⟩ := hD n hn (hF.below_threshold n hn)
  exact ⟨N, hN, hdesc⟩

/-- Conditional boundedness with only the two refined inputs visible. -/
theorem collatz_bounded_of_refinedCarry_and_lyapunov
    (hF : RefinedFinitaryCarryObstruction)
    (hD : LyapunovDescentHypothesis) :
    EveryPositiveOrbitBounded acceleratedStep :=
  collatz_bounded_of_diophantine_rigidity_and_descent
    (refinedCarry_rigidity_projection hF) hD

/-- Main conditional reduction, reusing the verified Level 6 implication. -/
theorem reachesOne_of_refinedCarry_and_lyapunov
    (hF : RefinedFinitaryCarryObstruction)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  have h6 : Level6 := refinedCarryLyapunovInput_iff_level6.mp ⟨hF, hD⟩
  intro n hn
  exact level6_implies_level7 h6 n (by omega)

/-- Packaged form of the main conditional reduction. -/
theorem reachesOne_of_refinedCarryLyapunovInput
    (h : RefinedCarryLyapunovInput) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n :=
  reachesOne_of_refinedCarry_and_lyapunov h.refinedCarry h.lyapunovDescent

/-- The missing bridge remains an explicit argument. -/
theorem reachesOne_of_refinedCarry_and_descentBridge
    (hF : RefinedFinitaryCarryObstruction)
    (hbridge : RefinedCarryDescentBridge) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n :=
  reachesOne_of_refinedCarry_and_lyapunov hF (hbridge hF)

/-- Under refined carry control, reaching one is equivalent to boundedness. -/
theorem reachesOne_iff_bounded_of_refinedCarry
    (hF : RefinedFinitaryCarryObstruction) :
    (∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) ↔
      EveryPositiveOrbitBounded acceleratedStep := by
  constructor
  · intro h n hn
    exact boundedOrbit_of_reachesOne (h n hn)
  · intro h n hn
    exact reachesOne_of_bounded_positive_orbits h hF.onlyTrivialCycles n (by omega)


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

/-- Global reaching-one implies the separate Lyapunov interface: for `n > 1`,
the hitting time of `1` is positive and is itself a strict-descent witness. -/
theorem lyapunov_of_reachesOne
    (hconv : ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) :
    LyapunovDescentHypothesis := by
  intro n hn _hfreq
  obtain ⟨N, hN⟩ := hconv n (by omega)
  have hNpos : 0 < N := by
    by_contra h
    have hNz : N = 0 := by omega
    subst N
    simp at hN
    omega
  refine ⟨N, by omega, ?_⟩
  change acceleratedStep^[N] n < n
  rw [hN]
  omega

/-- Global reaching-one also forces positive-cycle exclusion.  A periodic
point whose orbit reaches `1` is itself on the forward orbit of `1`, which
contains only `1` and `2`. -/
theorem onlyTrivialPositiveCycles_of_reachesOne
    (hconv : ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) :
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

/-- For the accelerated map, global reaching-one is exactly global
boundedness together with positive-cycle exclusion. -/
theorem reachesOne_iff_bounded_and_cycles :
    (∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) ↔
      EveryPositiveOrbitBounded acceleratedStep ∧
        OnlyTrivialPositiveCycles acceleratedStep := by
  constructor
  · intro hconv
    refine ⟨fun n hn => boundedOrbit_of_reachesOne (hconv n hn), ?_⟩
    exact onlyTrivialPositiveCycles_of_reachesOne hconv
  · rintro ⟨hb, hcycle⟩ n hn
    exact reachesOne_of_boundedOrbit
      (fun _ hm => acceleratedStep_pos hm) hn (hb n hn) hcycle acceleratedStep_two

/-- Zero is a positive-period fixed point outside the two permitted values.
This is why `PositivePeriodicPoint` and the carry interface must be restricted
to positive naturals. -/

theorem zero_is_nontrivial_periodic_without_positivity :
    (∃ p : ℕ, 0 < p ∧ acceleratedStep^[p] 0 = 0) ∧ 0 ≠ 1 ∧ 0 ≠ 2 := by
  refine ⟨⟨1, by norm_num, ?_⟩, by norm_num, by norm_num⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

def skipTwoDynamics (n : ℕ) : ℕ := n + 2

@[simp] theorem iterate_skipTwoDynamics (n k : ℕ) :
    skipTwoDynamics^[k] n = n + 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [skipTwoDynamics]
      omega

/-- Iteration by two preserves parity. -/
theorem skipTwoDynamics_parity (n k : ℕ) :
    (skipTwoDynamics^[k] n) % 2 = n % 2 := by
  rw [iterate_skipTwoDynamics]
  omega

/-- The two-step dynamics has no positive periodic point at all. -/
theorem skipTwoDynamics_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles skipTwoDynamics := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  rw [iterate_skipTwoDynamics] at hper
  omega

/-- The two-step dynamics never descends, at positive time or otherwise. -/
theorem skipTwoDynamics_no_descent (n : ℕ) :
    ¬ HasPositiveTimeDescent skipTwoDynamics n := by
  rintro ⟨N, _hN, hdesc⟩
  rw [iterate_skipTwoDynamics] at hdesc
  omega

@[simp] theorem skipTwoDynamics_oddCount_two (N : ℕ) :
    oddCountOn skipTwoDynamics 2 N = 0 := by
  unfold oddCountOn oddBit
  simp

@[simp] theorem skipTwoDynamics_cesaroMean_two (N : ℕ) :
    cesaroMeanOn skipTwoDynamics 2 N = 0 := by
  simp [cesaroMeanOn]

/-- The even two-step orbit has upper odd frequency zero. -/
theorem skipTwoDynamics_limsup_two :
    limsup (fun N => cesaroMeanOn skipTwoDynamics 2 N) atTop = 0 := by
  have h : Tendsto (fun N => cesaroMeanOn skipTwoDynamics 2 N) atTop (nhds 0) := by
    simpa only [skipTwoDynamics_cesaroMean_two] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  exact h.limsup_eq

/-- The logarithmic critical threshold is strictly positive. -/
theorem thetaCrit_pos : 0 < thetaCrit := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- The even two-step orbit satisfies the actual low-frequency predicate. -/
theorem skipTwoDynamics_low_frequency_two :
    HasOddFrequencyLimSupBelowOn skipTwoDynamics 2 thetaCrit := by
  rw [HasOddFrequencyLimSupBelowOn, skipTwoDynamics_limsup_two]
  exact thetaCrit_pos

/-- Low accelerated-orbit odd `limsup` and complete positive-cycle exclusion
do not, for arbitrary deterministic dynamics, imply positive-time descent. -/
theorem low_frequency_and_cycle_exclusion_do_not_imply_descent :
    HasOddFrequencyLimSupBelowOn skipTwoDynamics 2 thetaCrit ∧
      OnlyTrivialPositiveCycles skipTwoDynamics ∧
      ¬ HasPositiveTimeDescent skipTwoDynamics 2 :=
  ⟨skipTwoDynamics_low_frequency_two, skipTwoDynamics_onlyTrivialPositiveCycles,
    skipTwoDynamics_no_descent 2⟩

/-! ## The full generic refined schema still does not give descent

The strictly increasing map `n ↦ 2*n+2` has no positive periodic point.  Every
positive-time value is even, so at most the time-zero term can be odd.  Hence
**every** orbit has odd Cesàro frequency zero.  It therefore satisfies the
whole generic refined carry interface at the actual `thetaCrit`, while its
Lyapunov interface is false.  This countermodel concerns arbitrary dynamics;
it does not refute any hypothesis specialized to accelerated Collatz.
-/

/-- An affine strictly increasing map whose positive-time values are even. -/
def doubleShiftDynamics (n : ℕ) : ℕ := 2 * n + 2

/-- An explicit linear lower bound for its iterates. -/
theorem le_iterate_doubleShiftDynamics (n k : ℕ) :
    n + k ≤ doubleShiftDynamics^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      change n + (k + 1) ≤ 2 * (doubleShiftDynamics^[k] n) + 2
      omega

/-- The affine countermodel has no positive periodic point. -/
theorem doubleShiftDynamics_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles doubleShiftDynamics := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  have hbound := le_iterate_doubleShiftDynamics x p
  rw [hper] at hbound
  omega

/-- The affine countermodel has no positive-time descent. -/
theorem doubleShiftDynamics_no_descent (n : ℕ) :
    ¬ HasPositiveTimeDescent doubleShiftDynamics n := by
  rintro ⟨N, hN, hdesc⟩
  have hbound := le_iterate_doubleShiftDynamics n N
  omega

/-- Every positive-time value of the affine countermodel is even. -/
theorem doubleShiftDynamics_iterate_even (n k : ℕ) :
    (doubleShiftDynamics^[k + 1] n) % 2 = 0 := by
  rw [Function.iterate_succ_apply']
  unfold doubleShiftDynamics
  omega

/-- For a nonempty prefix, the only possible odd term is at time zero. -/
theorem doubleShiftDynamics_oddCount_of_pos {n N : ℕ} (hN : 0 < N) :
    oddCountOn doubleShiftDynamics n N = if n % 2 = 1 then 1 else 0 := by
  unfold oddCountOn oddBit
  by_cases hn : n % 2 = 1
  · rw [if_pos hn]
    rw [Finset.sum_eq_single 0]
    · simp [hn]
    · intro b _hb hb0
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega)
      have heven := doubleShiftDynamics_iterate_even n j
      rw [heven]
      norm_num
    · intro h
      exact False.elim (h (Finset.mem_range.mpr hN))
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro k _hk
    cases k with
    | zero => simp [hn]
    | succ k =>
        have heven := doubleShiftDynamics_iterate_even n k
        rw [heven]
        norm_num

/-- The affine countermodel's positive Cesàro prefixes are either `1/N` or
zero, according to the parity of the initial value. -/
theorem doubleShiftDynamics_cesaroMean_of_pos {n N : ℕ} (hN : 0 < N) :
    cesaroMeanOn doubleShiftDynamics n N =
      if n % 2 = 1 then 1 / (N : ℝ) else 0 := by
  unfold cesaroMeanOn
  rw [doubleShiftDynamics_oddCount_of_pos hN]
  by_cases hn : n % 2 = 1 <;> simp [hn]

/-- Every affine-countermodel orbit has zero odd Cesàro frequency. -/
theorem doubleShiftDynamics_tendsto_zero (n : ℕ) :
    Tendsto (fun N => cesaroMeanOn doubleShiftDynamics n N) atTop (nhds 0) := by
  by_cases hn : n % 2 = 1
  · refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [doubleShiftDynamics_cesaroMean_of_pos hN, if_pos hn]
  · refine (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [doubleShiftDynamics_cesaroMean_of_pos hN, if_neg hn]

/-- Every affine-countermodel orbit has upper odd frequency zero. -/
theorem doubleShiftDynamics_limsup_zero (n : ℕ) :
    limsup (fun N => cesaroMeanOn doubleShiftDynamics n N) atTop = 0 :=
  (doubleShiftDynamics_tendsto_zero n).limsup_eq

/-- The full generic refined interface holds for the affine countermodel at
exactly the same logarithmic threshold. -/
theorem doubleShiftDynamics_refinedCarry :
    RefinedFinitaryCarryObstructionOn doubleShiftDynamics thetaCrit := by
  refine ⟨?_, doubleShiftDynamics_onlyTrivialPositiveCycles⟩
  intro n _hn
  rw [HasOddFrequencyLimSupBelowOn, doubleShiftDynamics_limsup_zero]
  exact thetaCrit_pos

/-- The corresponding Lyapunov interface is false for the affine countermodel. -/
theorem doubleShiftDynamics_not_lyapunov :
    ¬ LyapunovDescentHypothesisOn doubleShiftDynamics thetaCrit := by
  intro hD
  have hlow : HasOddFrequencyLimSupBelowOn doubleShiftDynamics 2 thetaCrit := by
    rw [HasOddFrequencyLimSupBelowOn, doubleShiftDynamics_limsup_zero]
    exact thetaCrit_pos
  exact doubleShiftDynamics_no_descent 2 (hD 2 (by norm_num) hlow)

/-- Even all fields of the generic refined carry schema do not logically
supply Lyapunov descent. -/
theorem refinedCarry_does_not_supply_lyapunov_in_general :
    RefinedFinitaryCarryObstructionOn doubleShiftDynamics thetaCrit ∧
      ¬ LyapunovDescentHypothesisOn doubleShiftDynamics thetaCrit :=
  ⟨doubleShiftDynamics_refinedCarry, doubleShiftDynamics_not_lyapunov⟩

/-! ## Ordinary binary support is not accelerated parity

At starting value `1`, the ordinary binary word has one nonzero digit, so its
Cesàro means tend to zero. The odd two-step orbit `1, 3, 5, …` has Cesàro
means eventually equal to one. This concrete separation blocks any
observable-agnostic identification of ordinary binary carry control with
accelerated-parity rigidity. It does not assert high frequency for an actual
accelerated Collatz orbit.
-/

/-- The critical threshold is strictly below one. -/
theorem thetaCrit_lt_one : thetaCrit < 1 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [thetaCrit, div_lt_one hlog3]
  exact Real.log_lt_log (by norm_num) (by norm_num)

@[simp] theorem skipTwoDynamics_oddCount_one (N : ℕ) :
    oddCountOn skipTwoDynamics 1 N = N := by
  unfold oddCountOn oddBit
  simp

/-- For positive prefix lengths, every odd two-step Cesàro mean is one. -/
theorem skipTwoDynamics_cesaroMean_one_of_pos {N : ℕ} (hN : 0 < N) :
    cesaroMeanOn skipTwoDynamics 1 N = 1 := by
  unfold cesaroMeanOn
  rw [skipTwoDynamics_oddCount_one]
  exact div_self (by exact_mod_cast (Nat.ne_of_gt hN))

/-- The odd two-step Cesàro means tend to one; the value at prefix length zero
is irrelevant. -/
theorem skipTwoDynamics_tendsto_one :
    Tendsto (fun N => cesaroMeanOn skipTwoDynamics 1 N) atTop (nhds 1) := by
  apply Filter.EventuallyEq.tendsto
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact skipTwoDynamics_cesaroMean_one_of_pos hN

/-- The odd two-step orbit has upper odd frequency one. -/
theorem skipTwoDynamics_limsup_one :
    limsup (fun N => cesaroMeanOn skipTwoDynamics 1 N) atTop = 1 :=
  skipTwoDynamics_tendsto_one.limsup_eq

/-- The odd two-step orbit is not below the critical accelerated threshold. -/
theorem skipTwoDynamics_not_low_frequency_one :
    ¬ HasOddFrequencyLimSupBelowOn skipTwoDynamics 1 thetaCrit := by
  rw [HasOddFrequencyLimSupBelowOn, skipTwoDynamics_limsup_one]
  exact not_lt_of_ge thetaCrit_lt_one.le

/-- Number of nonzero ordinary base-two digits in a finite index prefix. -/
def binaryCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if n.testBit k = true then 1 else 0

/-- Cesàro mean of the ordinary binary digits of a fixed natural. -/
noncomputable def binaryCesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (binaryCount n N : ℝ) / (N : ℝ)

/-- Low upper frequency of the ordinary binary digits. -/
def HasBinaryFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => binaryCesaroMean n N) atTop < θ

/-- Every nonempty prefix of the binary word of `1` has exactly one nonzero
bit, namely the bit at index zero. -/
theorem binaryCount_one {N : ℕ} (hN : 0 < N) : binaryCount 1 N = 1 := by
  unfold binaryCount
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _hb hb0
    have hb1 : 1 ≤ b := by omega
    rw [show Nat.testBit 1 b = false from Nat.testBit_eq_false_of_lt
      (Nat.one_lt_two_pow_iff.mpr (by omega))]
    simp
  · intro h
    exact False.elim (h (Finset.mem_range.mpr hN))

/-- The binary Cesàro means of `1` are `1/N` for positive `N`. -/
theorem binaryCesaroMean_one_of_pos {N : ℕ} (hN : 0 < N) :
    binaryCesaroMean 1 N = 1 / (N : ℝ) := by
  unfold binaryCesaroMean
  rw [binaryCount_one hN]
  norm_num

/-- The ordinary binary frequency of the fixed natural `1` tends to zero. -/
theorem binaryCesaroMean_one_tendsto :
    Tendsto (fun N => binaryCesaroMean 1 N) atTop (nhds 0) := by
  refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (binaryCesaroMean_one_of_pos hN).symm

/-- The ordinary binary upper frequency of `1` is zero. -/
theorem binaryCesaroMean_one_limsup :
    limsup (fun N => binaryCesaroMean 1 N) atTop = 0 :=
  binaryCesaroMean_one_tendsto.limsup_eq

/-- The ordinary binary word of `1` satisfies the low-frequency predicate. -/
theorem binary_one_low_frequency : HasBinaryFrequencyLimSupBelow 1 thetaCrit := by
  rw [HasBinaryFrequencyLimSupBelow, binaryCesaroMean_one_limsup]
  exact thetaCrit_pos

/-- Ordinary binary low frequency does not definitionally or logically yield
accelerated-orbit low frequency for arbitrary deterministic dynamics. -/
theorem binary_low_does_not_give_accelerated_low :
    HasBinaryFrequencyLimSupBelow 1 thetaCrit ∧
      ¬ HasOddFrequencyLimSupBelowOn skipTwoDynamics 1 thetaCrit :=
  ⟨binary_one_low_frequency, skipTwoDynamics_not_low_frequency_one⟩


#print axioms CollatzFrontierReduction.onlyTrivialPositiveCycles_iff_no_nontrivial
#print axioms CollatzFrontierReduction.refinedCarry_iff_rigidity_and_cycles
#print axioms CollatzFrontierReduction.refinedCarryLyapunovInput_iff_level6
#print axioms CollatzFrontierReduction.strictDescent_of_refinedCarry_and_lyapunov
#print axioms CollatzFrontierReduction.reachesOne_of_refinedCarry_and_lyapunov
#print axioms CollatzFrontierReduction.lyapunov_of_reachesOne
#print axioms CollatzFrontierReduction.onlyTrivialPositiveCycles_of_reachesOne
#print axioms CollatzFrontierReduction.reachesOne_iff_bounded_and_cycles
#print axioms CollatzFrontierReduction.refinedCarry_does_not_supply_lyapunov_in_general
#print axioms CollatzFrontierReduction.binary_low_does_not_give_accelerated_low

end CollatzFrontierReduction

