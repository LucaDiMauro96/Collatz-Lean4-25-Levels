import Mathlib

set_option warningAsError true

/-!
# Level 5 frontier semantics: countermodels and exact distinctions

This autonomous component proves three negative statements needed by the
frontier-reduction interface.

* The raw sequence `1, 0, 1, 0, ...` has `liminf = 0` and `limsup = 1`.
  Thus low `liminf` does not imply low `limsup`.
* The Cesàro means of that sequence nevertheless tend to `1/2`.  The same
  periodic-average calculation applies to successor parity.  Successor
  dynamics therefore satisfies low upper accelerated-parity frequency while
  admitting no finite descent.  Cycle exclusion also holds vacuously.
* On the actual accelerated Collatz orbit of `1`, accelerated parity has
  Cesàro limit `1/2`, whereas the ordinary binary digits of the natural `1`
  have Cesàro limit `0`.  These observables cannot be interchanged.

No open Collatz assertion is assumed or proved here.
-/

namespace CollatzFrontierCountermodels

open Filter Function Finset
open scoped Topology BigOperators

/-- The raw alternating sequence `1, 0, 1, 0, ...`. -/
noncomputable def alternating (n : ℕ) : ℝ := if n % 2 = 0 then 1 else 0

lemma alternating_nonneg (n : ℕ) : 0 ≤ alternating n := by
  unfold alternating
  split_ifs <;> norm_num

lemma alternating_le_one (n : ℕ) : alternating n ≤ 1 := by
  unfold alternating
  split_ifs <;> norm_num

lemma frequently_alternating_eq_one : ∃ᶠ n in atTop, alternating n = 1 := by
  rw [frequently_atTop]
  intro a
  refine ⟨2 * a, by omega, ?_⟩
  simp [alternating, Nat.mul_mod_right]

lemma frequently_alternating_eq_zero : ∃ᶠ n in atTop, alternating n = 0 := by
  rw [frequently_atTop]
  intro a
  refine ⟨2 * a + 1, by omega, ?_⟩
  simp [alternating, Nat.add_mod, Nat.mul_mod_right]

/-- The lower limit of the raw alternating sequence is exactly zero. -/
theorem liminf_alternating : liminf alternating atTop = 0 := by
  apply le_antisymm
  · apply liminf_le_of_frequently_le _
      (isBoundedUnder_of ⟨0, alternating_nonneg⟩)
    exact frequently_alternating_eq_zero.mono fun n hn => hn.le
  · exact le_liminf_of_le
      (isCoboundedUnder_ge_of_le atTop alternating_le_one)
      (Eventually.of_forall alternating_nonneg)

/-- The upper limit of the raw alternating sequence is exactly one. -/
theorem limsup_alternating : limsup alternating atTop = 1 := by
  apply le_antisymm
  · exact limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop alternating_nonneg)
      (Eventually.of_forall alternating_le_one)
  · apply le_limsup_of_frequently_le _
      (isBoundedUnder_of ⟨1, alternating_le_one⟩)
    exact frequently_alternating_eq_one.mono fun n hn => hn.ge

/-- The critical logarithmic frequency threshold used in the frontier files. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

theorem thetaCrit_pos : 0 < thetaCrit := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem thetaCrit_lt_one : thetaCrit < 1 := by
  rw [thetaCrit, div_lt_one (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- A raw sequence has low `liminf` at `thetaCrit`, but not low `limsup`.
No `liminf`-to-`limsup` reduction is therefore valid. -/
theorem low_liminf_does_not_imply_low_limsup :
    liminf alternating atTop < thetaCrit ∧
      ¬ limsup alternating atTop < thetaCrit := by
  rw [liminf_alternating, limsup_alternating]
  exact ⟨thetaCrit_pos, not_lt_of_ge thetaCrit_lt_one.le⟩

/-- The average of the first `N` values of a real sequence. -/
noncomputable def prefixAverage (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ k ∈ range N, f k) / N

private lemma sum_range_mul_period (f : ℕ → ℝ) {m : ℕ}
    (hf : Periodic f m) : ∀ q : ℕ,
      (∑ k ∈ range (q * m), f k) = q * (∑ k ∈ range m, f k)
  | 0 => by simp
  | q + 1 => by
      rw [Nat.succ_mul, sum_range_add, sum_range_mul_period f hf q]
      have hshift : (∑ k ∈ range m, f (q * m + k)) = ∑ k ∈ range m, f k := by
        apply sum_congr rfl
        intro k hk
        have hp := hf.nsmul q
        simpa [nsmul_eq_mul, Nat.add_comm] using hp k
      rw [hshift]
      push_cast
      ring

private lemma sum_range_div_mod_period (f : ℕ → ℝ) {m : ℕ}
    (hf : Periodic f m) (N : ℕ) :
    (∑ k ∈ range N, f k) =
      (N / m : ℕ) * (∑ k ∈ range m, f k) + ∑ k ∈ range (N % m), f k := by
  conv_lhs => rw [← Nat.div_add_mod N m]
  rw [Nat.mul_comm m (N / m), sum_range_add, sum_range_mul_period f hf]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hp := hf.nsmul (N / m)
  simpa [nsmul_eq_mul, Nat.add_comm] using hp k

private lemma tendsto_nat_div_ratio {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ => ((N / m : ℕ) : ℝ) / N) atTop (𝓝 (1 / m)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hmod := tendsto_mod_div_atTop_nhds_zero_nat hm
  have hlim : Tendsto (fun N : ℕ => (1 - ((N % m : ℕ) : ℝ) / N) / m)
      atTop (𝓝 ((1 - 0) / m)) :=
    (tendsto_const_nhds.sub hmod).div_const (m : ℝ)
  simpa only [sub_zero] using hlim.congr' (by
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hreal : (m : ℝ) * (N / m : ℕ) + (N % m : ℕ) = N := by
      exact_mod_cast Nat.div_add_mod N m
    have hq : ((N / m : ℕ) : ℝ) = ((N : ℝ) - (N % m : ℕ)) / m := by
      apply (eq_div_iff hm0).2
      nlinarith
    rw [hq]
    field_simp)

/-- A nonnegative periodic sequence has Cesàro limit equal to its average
over one period. -/
theorem tendsto_prefixAverage_of_periodic {f : ℕ → ℝ} {m : ℕ}
    (hm : 0 < m) (hf : Periodic f m) (hf0 : ∀ k, 0 ≤ f k) :
    Tendsto (prefixAverage f) atTop
      (𝓝 ((∑ k ∈ range m, f k) / m)) := by
  let S : ℝ := ∑ k ∈ range m, f k
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => hf0 k
  have hrem0 : ∀ᶠ N : ℕ in atTop,
      0 ≤ ∑ k ∈ range (N % m), f k :=
    .of_forall fun N => sum_nonneg fun k _ => hf0 k
  have hremB : ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ range (N % m), f k) ≤ S := by
    filter_upwards [] with N
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_range] at hk ⊢
      exact hk.trans (Nat.mod_lt N hm)
    · intro k hk hkm
      exact hf0 k
  have hrem : Tendsto (fun N : ℕ => (∑ k ∈ range (N % m), f k) / N)
      atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hrem0 hremB tendsto_natCast_atTop_atTop
  have hmain := (tendsto_nat_div_ratio hm).const_mul S
  have hadd := hmain.add hrem
  have heq : prefixAverage f = fun N : ℕ =>
      S * (((N / m : ℕ) : ℝ) / N) + (∑ k ∈ range (N % m), f k) / N := by
    funext N
    unfold prefixAverage
    rw [sum_range_div_mod_period f hf N]
    ring
  rw [heq]
  convert hadd using 1
  simp [S, div_eq_mul_inv, mul_comm]

/-- The alternating sequence has period two. -/
theorem alternating_periodic : Periodic alternating 2 := by
  intro k
  unfold alternating
  have hmod : (k + 2) % 2 = k % 2 := by omega
  rw [hmod]

/-- Its sum over one period is one. -/
theorem alternating_sum_two : (∑ k ∈ range 2, alternating k) = 1 := by
  rw [show range 2 = {0, 1} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [alternating]

/-- The raw alternating sequence does not converge, but its Cesàro means do. -/
theorem alternating_tendsto_prefixAverage :
    Tendsto (prefixAverage alternating) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := tendsto_prefixAverage_of_periodic
    (f := alternating) (m := 2) (by omega)
    alternating_periodic alternating_nonneg
  rw [alternating_sum_two] at h
  norm_num at h
  exact h

/-- A natural-valued deterministic parity observable, as a real sequence. -/
noncomputable def orbitOddReal (T : ℕ → ℕ) (n : ℕ) (k : ℕ) : ℝ :=
  if (T^[k] n) % 2 = 1 then 1 else 0

/-- Low upper Cesàro frequency for the parity of a deterministic orbit. -/
def HasOddFrequencyLimSupBelow (T : ℕ → ℕ) (n : ℕ) (θ : ℝ) : Prop :=
  limsup (prefixAverage (orbitOddReal T n)) atTop < θ

/-- Actual finite descent; time zero is allowed but can never witness it. -/
def HasFiniteDescent (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n < n

/-- Every positive periodic point is one of the two permitted trivial points. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, (0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x) → x = 1 ∨ x = 2

/-- The successor countermodel. -/
def successorDynamics (n : ℕ) : ℕ := n + 1

@[simp] theorem iterate_successorDynamics (n k : ℕ) :
    successorDynamics^[k] n = n + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl

/-- Successor parity is periodic with period two. -/
theorem successorOdd_periodic (n : ℕ) :
    Periodic (orbitOddReal successorDynamics n) 2 := by
  intro k
  unfold orbitOddReal
  rw [iterate_successorDynamics, iterate_successorDynamics]
  have hmod : (n + (k + 2)) % 2 = (n + k) % 2 := by omega
  rw [hmod]

/-- One of the first two successor-parity values is odd. -/
theorem successorOdd_sum_two (n : ℕ) :
    (∑ k ∈ range 2, orbitOddReal successorDynamics n k) = 1 := by
  have hpair : orbitOddReal successorDynamics n 0 +
      orbitOddReal successorDynamics n 1 = 1 := by
    unfold orbitOddReal
    simp only [iterate_successorDynamics, add_zero]
    by_cases h : n % 2 = 1
    · have hn : (n + 1) % 2 = 0 := by omega
      simp [h, hn]
    · have hn0 : n % 2 = 0 := by omega
      have hn1 : (n + 1) % 2 = 1 := by omega
      simp [h, hn1]
  simpa [Finset.sum_range_succ, add_assoc] using hpair

/-- Every successor orbit has parity Cesàro limit `1/2`. -/
theorem successorOdd_tendsto (n : ℕ) :
    Tendsto (prefixAverage (orbitOddReal successorDynamics n)) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  have h := tendsto_prefixAverage_of_periodic
    (f := orbitOddReal successorDynamics n) (m := 2) (by omega)
    (successorOdd_periodic n) (fun k => by
      unfold orbitOddReal
      split_ifs <;> norm_num)
  rw [successorOdd_sum_two] at h
  norm_num at h
  exact h

theorem successorOdd_limsup (n : ℕ) :
    limsup (prefixAverage (orbitOddReal successorDynamics n)) atTop = 1 / 2 :=
  (successorOdd_tendsto n).limsup_eq

/-- The numerical comparison `1/2 < log 2 / log 3`. -/
theorem half_lt_thetaCrit : (1 / 2 : ℝ) < thetaCrit := by
  have h34 : Real.log 3 < Real.log 4 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    calc
      Real.log 4 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
      _ = (2 : ℕ) * Real.log 2 := Real.log_pow 2 2
      _ = 2 * Real.log 2 := by norm_num
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [thetaCrit, lt_div_iff₀ hlog3]
  rw [h4] at h34
  linarith

/-- Every successor orbit satisfies the low-`limsup` threshold. -/
theorem successorDynamics_low_frequency (n : ℕ) :
    HasOddFrequencyLimSupBelow successorDynamics n thetaCrit := by
  rw [HasOddFrequencyLimSupBelow, successorOdd_limsup]
  exact half_lt_thetaCrit

/-- No successor orbit ever descends below its initial value. -/
theorem successorDynamics_no_descent (n : ℕ) :
    ¬ HasFiniteDescent successorDynamics n := by
  rintro ⟨k, hk⟩
  rw [iterate_successorDynamics] at hk
  omega

/-- Successor dynamics has no positive periodic points. -/
theorem successorDynamics_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles successorDynamics := by
  intro x hx
  obtain ⟨p, hp, hperiod⟩ := hx.2
  rw [iterate_successorDynamics] at hperiod
  omega

/-- Low upper parity frequency and full positive-cycle exclusion together do
not imply finite descent.  Lyapunov descent remains a separate input. -/
theorem low_frequency_and_cycle_exclusion_do_not_imply_descent :
    HasOddFrequencyLimSupBelow successorDynamics 2 thetaCrit ∧
      OnlyTrivialPositiveCycles successorDynamics ∧
      ¬ HasFiniteDescent successorDynamics 2 := by
  exact ⟨successorDynamics_low_frequency 2,
    successorDynamics_onlyTrivialPositiveCycles, successorDynamics_no_descent 2⟩

/-- The accelerated Collatz map, used only for the semantic comparison below. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Its orbit, with time zero equal to the input. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

lemma acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- The accelerated orbit of `1` alternates exactly between `1` and `2`. -/
theorem acceleratedOrbit_one (k : ℕ) :
    acceleratedOrbit 1 k = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [acceleratedOrbit_succ, ih]
      by_cases hk : k % 2 = 0
      · have hk' : (k + 1) % 2 = 1 := by omega
        simp [hk, hk']
      · have hk0 : k % 2 = 1 := by omega
        have hk' : (k + 1) % 2 = 0 := by omega
        simp [hk0, hk']

/-- The actual accelerated parity stream of `1` is the raw alternating stream. -/
theorem accelerated_one_orbitOddReal :
    orbitOddReal acceleratedStep 1 = alternating := by
  funext k
  unfold orbitOddReal alternating
  change (if (acceleratedOrbit 1 k) % 2 = 1 then (1 : ℝ) else 0) = _
  rw [acceleratedOrbit_one]
  by_cases hk : k % 2 = 0 <;> simp [hk]

/-- Accelerated parity on the trivial natural cycle has frequency `1/2`. -/
theorem accelerated_one_parity_tendsto :
    Tendsto (prefixAverage (orbitOddReal acceleratedStep 1)) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  rw [accelerated_one_orbitOddReal]
  exact alternating_tendsto_prefixAverage

/-- The ordinary base-two digits of a natural, as a real sequence. -/
noncomputable def binaryReal (n : ℕ) (k : ℕ) : ℝ :=
  if n.testBit k = true then 1 else 0

/-- The only nonzero ordinary binary digit of `1` occurs at index zero. -/
theorem binaryReal_one (k : ℕ) : binaryReal 1 k = if k = 0 then 1 else 0 := by
  unfold binaryReal
  cases k with
  | zero => norm_num [Nat.testBit]
  | succ k =>
      have hlt : 1 < 2 ^ (k + 1) :=
        Nat.one_lt_pow (by omega) (by norm_num)
      simp [Nat.testBit_eq_false_of_lt hlt]

/-- The binary-prefix sum of `1` is zero at time zero and one thereafter. -/
theorem sum_binaryReal_one (N : ℕ) :
    (∑ k ∈ range N, binaryReal 1 k) = if N = 0 then 0 else 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_range_succ, ih, binaryReal_one]
      by_cases hN : N = 0
      · subst N
        norm_num
      · simp [hN]

/-- The ordinary binary digits of `1` have Cesàro limit zero. -/
theorem binary_one_tendsto_prefixAverage :
    Tendsto (prefixAverage (binaryReal 1)) atTop (𝓝 0) := by
  apply tendsto_one_div_atTop_nhds_zero_nat.congr'
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [prefixAverage, sum_binaryReal_one]
  simp [hN]

/-- On the same natural `1`, accelerated-orbit parity frequency is `1/2`,
while ordinary binary-digit frequency is `0`. -/
theorem accelerated_parity_frequency_ne_binary_frequency :
    limsup (prefixAverage (orbitOddReal acceleratedStep 1)) atTop = 1 / 2 ∧
      limsup (prefixAverage (binaryReal 1)) atTop = 0 ∧
      (1 / 2 : ℝ) ≠ 0 := by
  exact ⟨accelerated_one_parity_tendsto.limsup_eq,
    binary_one_tendsto_prefixAverage.limsup_eq, by norm_num⟩

#print axioms CollatzFrontierCountermodels.liminf_alternating
#print axioms CollatzFrontierCountermodels.limsup_alternating
#print axioms CollatzFrontierCountermodels.low_liminf_does_not_imply_low_limsup
#print axioms CollatzFrontierCountermodels.tendsto_prefixAverage_of_periodic
#print axioms CollatzFrontierCountermodels.alternating_tendsto_prefixAverage
#print axioms CollatzFrontierCountermodels.successorOdd_tendsto
#print axioms CollatzFrontierCountermodels.successorDynamics_low_frequency
#print axioms CollatzFrontierCountermodels.low_frequency_and_cycle_exclusion_do_not_imply_descent
#print axioms CollatzFrontierCountermodels.acceleratedOrbit_one
#print axioms CollatzFrontierCountermodels.accelerated_one_parity_tendsto
#print axioms CollatzFrontierCountermodels.binary_one_tendsto_prefixAverage
#print axioms CollatzFrontierCountermodels.accelerated_parity_frequency_ne_binary_frequency

end CollatzFrontierCountermodels
