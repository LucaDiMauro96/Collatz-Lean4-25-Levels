import Mathlib

/-!
# Independent audit of the Level 4 finitary 2-adic bridge

This autonomous file records countermodels for strengthenings which are not
valid. It proves no Collatz conjecture and introduces no axioms.
-/

namespace CollatzLevel4Audit

set_option autoImplicit false
set_option warningAsError true

/-- A proposed finitary test which inspects just one, existentially chosen,
residue. The ambient family need not even be coherent. -/
def WeakFinitary (z : ∀ k : ℕ, ZMod (2 ^ k)) : Prop :=
  ∃ L n : ℕ, z L = (n : ZMod (2 ^ L))

/-- At level zero the modulus is `2^0 = 1`, so every comparison is trivial. -/
theorem level_zero_comparison_trivial (z : ∀ k : ℕ, ZMod (2 ^ k)) (n : ℕ) :
    z 0 = (n : ZMod (2 ^ 0)) := by
  have hsub : Subsingleton (ZMod (2 ^ 0)) := by
    rw [pow_zero]
    infer_instance
  exact hsub.elim _ _

/-- Consequently the one-level existential test classifies every family as
finitary. A nat-image characterization must use all levels (or unbounded
levels), not one arbitrary level and certainly not `L = 0`. -/
theorem weakFinitary_every (z : ∀ k : ℕ, ZMod (2 ^ k)) : WeakFinitary z := by
  exact ⟨0, 0, level_zero_comparison_trivial z 0⟩

/-- The natural numbers `0` and `2^L` have the same residue at level `L`. -/
theorem zero_eq_twoPow_at_level (L : ℕ) :
    ((0 : ℕ) : ZMod (2 ^ L)) = ((2 ^ L : ℕ) : ZMod (2 ^ L)) := by
  simp

/-- They nevertheless have different residues at the next level. -/
theorem zero_ne_twoPow_at_next_level (L : ℕ) :
    ((0 : ℕ) : ZMod (2 ^ (L + 1))) ≠ ((2 ^ L : ℕ) : ZMod (2 ^ (L + 1))) := by
  intro h
  have hzero : ((2 ^ L : ℕ) : ZMod (2 ^ (L + 1))) = 0 := by
    simpa using h.symm
  have hdvd : 2 ^ (L + 1) ∣ 2 ^ L :=
    (ZMod.natCast_eq_zero_iff (2 ^ L) (2 ^ (L + 1))).1 hzero
  have hpos : 0 < 2 ^ L := by positivity
  have hle := Nat.le_of_dvd hpos hdvd
  rw [pow_succ] at hle
  omega

/-- Equality at a prescribed level does not propagate upwards. -/
theorem one_level_comparison_cannot_determine_next (L : ℕ) :
    (((0 : ℕ) : ZMod (2 ^ L)) = ((2 ^ L : ℕ) : ZMod (2 ^ L))) ∧
    (((0 : ℕ) : ZMod (2 ^ (L + 1))) ≠ ((2 ^ L : ℕ) : ZMod (2 ^ (L + 1)))) :=
  ⟨zero_eq_twoPow_at_level L, zero_ne_twoPow_at_next_level L⟩

/-- The correction recurrence for an all-odd prefix, exactly as in the finite
Euler identity: at time `i`, `C' = 3C + 2^i`. -/
def allOddCorrectionZ : ℕ → ℤ
  | 0 => 0
  | k + 1 => 3 * allOddCorrectionZ k + 2 ^ k

@[simp] theorem allOddCorrectionZ_zero : allOddCorrectionZ 0 = 0 := rfl

@[simp] theorem allOddCorrectionZ_succ (k : ℕ) :
    allOddCorrectionZ (k + 1) = 3 * allOddCorrectionZ k + 2 ^ k := rfl

/-- The length-two all-odd word has `S = 2` and `C = 5`. -/
theorem allOddCorrectionZ_two : allOddCorrectionZ 2 = 5 := by
  norm_num [allOddCorrectionZ]

/-- Positive odd count alone does not imply positivity of
`Λ = 2^k - 3^S`. -/
theorem oddCount_pos_does_not_force_lambda_pos :
    ∃ k S : ℕ, 0 < S ∧ (2 : ℤ) ^ k - 3 ^ S < 0 := by
  exact ⟨2, 2, by norm_num, by norm_num⟩

/-- For the length-two all-odd word, the global cycle equation has the unique
rational solution `z = -1`. -/
theorem allOdd_rational_state_iff (z : ℚ) :
    ((2 : ℚ) ^ 2 - 3 ^ 2) * z = (allOddCorrectionZ 2 : ℚ) ↔ z = -1 := by
  norm_num [allOddCorrectionZ]
  constructor <;> intro h <;> linarith

/-- In particular, a periodic parity word with positive odd count need not
represent a positive rational (let alone a positive natural) state. -/
theorem allOdd_no_positive_rational_state :
    ¬ ∃ z : ℚ, 0 < z ∧
      ((2 : ℚ) ^ 2 - 3 ^ 2) * z = (allOddCorrectionZ 2 : ℚ) := by
  rintro ⟨z, hz, heq⟩
  have hzneg : z = -1 := (allOdd_rational_state_iff z).1 heq
  linarith

/-- A positive `Λ` yields a positive rational quotient when `C > 0`, but it
need not yield an integer: the length-three word with one odd step at time zero
has `Λ = 5` and `C = 1`, hence state `1/5`. -/
theorem positive_lambda_rational_state_need_not_be_integral :
    ∃ k S : ℕ, ∃ C z : ℚ, 0 < C ∧ 0 < (2 : ℚ) ^ k - 3 ^ S ∧
      ((2 : ℚ) ^ k - 3 ^ S) * z = C ∧ z ∉ Set.range (fun n : ℕ => (n : ℚ)) := by
  refine ⟨3, 1, 1, 1 / 5, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨n, hn⟩
  norm_num at hn
  have hmul : (5 : ℚ) * n = 1 := by linarith
  have hint : 5 * n = 1 := by exact_mod_cast hmul
  omega

/-- Boundedness of a deterministic natural-valued orbit. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Reaching one at a finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- Every positive periodic point is one of the two trivial Collatz points. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, (0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x) → x = 1 ∨ x = 2

/-- Actual finite descent, the conclusion supplied separately by the Level 1
Lyapunov-descent interface. -/
def HasFiniteDescent (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n < n

/-- The successor dynamics used as a countermodel below. -/
def successorDynamics (n : ℕ) : ℕ := n + 1

@[simp] theorem iterate_successorDynamics (n k : ℕ) :
    successorDynamics^[k] n = n + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl

/-- The successor dynamics has no positive periodic point at all, so its cycle
exclusion property holds vacuously. -/
theorem successorDynamics_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles successorDynamics := by
  intro x hx
  obtain ⟨p, hp, hperiod⟩ := hx.2
  rw [iterate_successorDynamics] at hperiod
  omega

/-- No successor orbit ever descends below its initial value. -/
theorem successorDynamics_no_descent (n : ℕ) :
    ¬ HasFiniteDescent successorDynamics n := by
  rintro ⟨k, hk⟩
  rw [iterate_successorDynamics] at hk
  omega

/-- The successor orbit of `2` is unbounded. -/
theorem successorDynamics_two_unbounded :
    ¬ BoundedOrbit successorDynamics 2 := by
  rintro ⟨B, hB⟩
  have h := hB (B + 1)
  rw [iterate_successorDynamics] at h
  omega

/-- The successor orbit of `2` never reaches one. -/
theorem successorDynamics_two_not_reachesOne :
    ¬ ReachesOne successorDynamics 2 := by
  rintro ⟨k, hk⟩
  rw [iterate_successorDynamics] at hk
  omega

/-- Cycle exclusion on its own cannot replace the separate descent and
boundedness inputs in the Level 4 to Level 5 closure. -/
theorem cycle_exclusion_alone_is_insufficient :
    ∃ T : ℕ → ℕ, OnlyTrivialPositiveCycles T ∧
      ¬ HasFiniteDescent T 2 ∧ ¬ BoundedOrbit T 2 ∧ ¬ ReachesOne T 2 := by
  exact ⟨successorDynamics, successorDynamics_onlyTrivialPositiveCycles,
    successorDynamics_no_descent 2, successorDynamics_two_unbounded,
    successorDynamics_two_not_reachesOne⟩

/-! ### A quantitative low-frequency countermodel to automatic descent -/

open Function Filter Finset
open scoped Topology BigOperators

/-- The parity observable of a deterministic orbit, as a real number. -/
noncomputable def orbitOddReal (T : ℕ → ℕ) (n : ℕ) (k : ℕ) : ℝ :=
  if (T^[k] n) % 2 = 1 then 1 else 0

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

/-- A nonnegative periodic sequence has a Cesàro limit equal to its average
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

/-- Successor parity alternates with period two. -/
theorem successorOdd_periodic (n : ℕ) :
    Periodic (orbitOddReal successorDynamics n) 2 := by
  intro k
  unfold orbitOddReal
  rw [iterate_successorDynamics, iterate_successorDynamics]
  have hmod : (n + (k + 2)) % 2 = (n + k) % 2 := by omega
  rw [hmod]

/-- One of the first two successor-parity bits is odd and the other even. -/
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

/-- Every successor orbit has odd-frequency Cesàro limit `1/2`. -/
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

/-- The upper Cesàro frequency is therefore exactly `1/2`. -/
theorem successorOdd_limsup (n : ℕ) :
    limsup (prefixAverage (orbitOddReal successorDynamics n)) atTop = 1 / 2 :=
  (successorOdd_tendsto n).limsup_eq

/-- The same critical frequency as Levels 1 and 4. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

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

/-- Low upper Cesàro frequency for a deterministic orbit. -/
def HasOddFrequencyLimSupBelow (T : ℕ → ℕ) (n : ℕ) (θ : ℝ) : Prop :=
  limsup (prefixAverage (orbitOddReal T n)) atTop < θ

/-- Every successor orbit satisfies the low-frequency threshold. -/
theorem successorDynamics_low_frequency (n : ℕ) :
    HasOddFrequencyLimSupBelow successorDynamics n thetaCrit := by
  rw [HasOddFrequencyLimSupBelow, successorOdd_limsup]
  exact half_lt_thetaCrit

/-- Even the conjunction of low upper Cesàro frequency and complete exclusion
of positive cycles does not imply actual descent. The separate Lyapunov
hypothesis is therefore indispensable in any general closure theorem. -/
theorem low_frequency_and_cycle_exclusion_do_not_imply_descent :
    HasOddFrequencyLimSupBelow successorDynamics 2 thetaCrit ∧
      OnlyTrivialPositiveCycles successorDynamics ∧
      ¬ HasFiniteDescent successorDynamics 2 := by
  exact ⟨successorDynamics_low_frequency 2,
    successorDynamics_onlyTrivialPositiveCycles, successorDynamics_no_descent 2⟩

/-- The accelerated Collatz map, used only to distinguish its parity vector
from the ordinary binary expansion in the finitary-program component. -/
def collatzAcceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- One bit of the accelerated Collatz parity vector. -/
def acceleratedParityBit (n k : ℕ) : Bool :=
  decide ((collatzAcceleratedStep^[k] n) % 2 = 1)

/-- Base-two digits and accelerated Collatz parity bits are different already
at the trivial cycle: at time two the latter is odd again, while `1` has no
binary digit at index two. -/
theorem binary_digits_are_not_accelerated_parityVector :
    acceleratedParityBit 1 2 = true ∧ Nat.testBit 1 2 = false := by
  constructor
  · norm_num [acceleratedParityBit, collatzAcceleratedStep,
      Function.iterate_succ_apply']
  · decide

/-- Positive pointwise semantics does not include a requirement at zero. -/
def BoxPointwise (P : ℕ → Prop) : Prop := ∀ n : ℕ, 0 < n → P n

/-- A finitary modal quantifier ranging over *all* natural images includes zero. -/
def BoxAllNat (P : ℕ → Prop) : Prop := ∀ n : ℕ, P n

/-- If finitary programs are allowed to be the image of zero, an unrestricted
`BoxFinitary` is not equivalent to positive-only `BoxPointwise`: positivity of
the representing natural is necessary, or `P 0` must separately hold. -/
theorem positive_pointwise_not_all_nat :
    BoxPointwise (fun n => n ≠ 0) ∧ ¬ BoxAllNat (fun n => n ≠ 0) := by
  constructor
  · intro n hn
    omega
  · intro h
    exact h 0 rfl

/-- The length-`k` dyadic block from Levels 2 and 3. -/
def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- Quantitative dyadic-box semantics. -/
def BoxQuantDyadic (k : ℕ) (p : ℝ) (P : ℕ → Prop) : Prop := by
  classical
  exact p ≤ ((dyadicBlock k).filter P).card / (2 ^ k : ℝ)

/-- Asymptotic dyadic density one. -/
def BoxAsDyadic (P : ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p P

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

@[simp] theorem card_dyadicBlock (k : ℕ) : (dyadicBlock k).card = 2 ^ k := by
  rw [dyadicBlock_eq_image, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b h
    change 2 ^ k + a = 2 ^ k + b at h
    omega

lemma one_le_of_mem_dyadicBlock {k n : ℕ} (hn : n ∈ dyadicBlock k) : 1 ≤ n := by
  have hlo : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
  have hpow : 0 < 2 ^ k := pow_pos (by omega) k
  omega

lemma lower_le_of_mem_dyadicBlock {k n : ℕ} (hn : n ∈ dyadicBlock k) :
    2 ^ k ≤ n :=
  (Finset.mem_Ico.mp hn).1

/-- A predicate true throughout a dyadic block has proportion one. -/
lemma boxQuantDyadic_of_forall {k : ℕ} {p : ℝ} {P : ℕ → Prop}
    (hp : p ≤ 1) (hP : ∀ n ∈ dyadicBlock k, P n) :
    BoxQuantDyadic k p P := by
  classical
  rw [BoxQuantDyadic, Finset.filter_eq_self.mpr hP, card_dyadicBlock]
  simpa [Nat.cast_pow] using hp

/-- Pointwise truth implies asymptotic dyadic density one. -/
theorem boxAsDyadic_of_boxPointwise {P : ℕ → Prop}
    (hP : BoxPointwise P) : BoxAsDyadic P := by
  intro p hp
  exact ⟨0, fun k _ => boxQuantDyadic_of_forall hp.le
    (fun n hn => hP n (one_le_of_mem_dyadicBlock hn))⟩

/-- From scale two onwards, no member of a dyadic block equals two. -/
lemma ne_two_of_mem_dyadicBlock {k n : ℕ} (hk : 2 ≤ k)
    (hn : n ∈ dyadicBlock k) : n ≠ 2 := by
  have hlo := lower_le_of_mem_dyadicBlock hn
  have hpow : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  norm_num at hpow
  omega

/-- A concrete asymptotic dyadic density-one predicate which fails at `2`. -/
theorem boxAsDyadic_ne_two : BoxAsDyadic (fun n => n ≠ 2) := by
  intro p hp
  refine ⟨2, fun k hk => boxQuantDyadic_of_forall hp.le ?_⟩
  intro n hn
  exact ne_two_of_mem_dyadicBlock hk hn

theorem not_boxPointwise_ne_two : ¬ BoxPointwise (fun n => n ≠ 2) := by
  intro h
  exact h 2 (by omega) rfl

/-- No universal inverse `BoxAsDyadic → BoxPointwise` is available. -/
theorem not_universal_boxPointwise_transfer :
    ¬ (∀ P : ℕ → Prop, BoxAsDyadic P → BoxPointwise P) := by
  intro H
  exact not_boxPointwise_ne_two (H _ boxAsDyadic_ne_two)

#print axioms CollatzLevel4Audit.weakFinitary_every
#print axioms CollatzLevel4Audit.one_level_comparison_cannot_determine_next
#print axioms CollatzLevel4Audit.allOdd_no_positive_rational_state
#print axioms CollatzLevel4Audit.positive_lambda_rational_state_need_not_be_integral
#print axioms CollatzLevel4Audit.cycle_exclusion_alone_is_insufficient
#print axioms CollatzLevel4Audit.low_frequency_and_cycle_exclusion_do_not_imply_descent
#print axioms CollatzLevel4Audit.binary_digits_are_not_accelerated_parityVector
#print axioms CollatzLevel4Audit.positive_pointwise_not_all_nat
#print axioms CollatzLevel4Audit.not_universal_boxPointwise_transfer

end CollatzLevel4Audit
