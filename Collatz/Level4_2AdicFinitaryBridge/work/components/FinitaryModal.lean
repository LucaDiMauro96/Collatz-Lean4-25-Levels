import Mathlib

/-!
# Level 4: finitary binary programs, carry obstruction, and modal semantics

This autonomous component makes the finitary/natural-image bridge at the level
of binary programs.  A finitary program has only finitely many nonzero bits.
Such programs are exactly the streams `Nat.testBit n`.  The modal equivalence
below is a consequence of that characterization; it is not an inverse
`BoxAsDyadic → BoxPointwise` theorem.

The carry obstruction is also kept separate from dynamics.  A finitary program
has Cesàro frequency tending to zero.  Consequently it cannot be typical with
any nonzero asymptotic frequency.  This arithmetic fact does not imply strict
descent for an arbitrary deterministic dynamical system.
-/

set_option warningAsError true
set_option autoImplicit false

namespace CollatzLevel4Finitary

open Filter Function
open scoped Topology BigOperators

/-- A binary program, with its least significant bit at time zero. -/
abbrev Program := ℕ → Bool

/-- The binary program of a natural number. -/
def bitProgram (n : ℕ) : Program := fun k => n.testBit k

/-- The identically zero program. -/
def zeroProgram : Program := fun _ => false

/-- A program is finitary when all its bits from some position onwards vanish. -/
def IsFinitaryProgram (ω : Program) : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ω k = false

/-- Positive finitary programs exclude the unique program represented by zero. -/
def IsPositiveFinitaryProgram (ω : Program) : Prop :=
  IsFinitaryProgram ω ∧ ω ≠ zeroProgram

/-- Code the first `N` bits without arithmetic carries, using bitwise union. -/
def prefixCode (ω : Program) : ℕ → ℕ
  | 0 => 0
  | N + 1 => prefixCode ω N ||| (if ω N = true then 2 ^ N else 0)

@[simp] theorem prefixCode_zero (ω : Program) : prefixCode ω 0 = 0 := rfl

@[simp] theorem bitProgram_zero : bitProgram 0 = zeroProgram := by
  funext k
  exact Nat.zero_testBit k

/-- The coded prefix recovers precisely the bits below its length. -/
theorem testBit_prefixCode (ω : Program) (N k : ℕ) :
    (prefixCode ω N).testBit k = if k < N then ω k else false := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [prefixCode, Nat.testBit_lor, ih]
      have hnew : (if ω N = true then 2 ^ N else 0).testBit k =
          (if ω N = true then decide (N = k) else false) := by
        by_cases hω : ω N = true
        · simp [hω, Nat.testBit_two_pow]
        · simp [hω]
      rw [hnew]
      by_cases hlt : k < N
      · have hne : N ≠ k := by omega
        simp [hlt, Nat.lt_succ_of_lt hlt, hne]
      · by_cases heq : k = N
        · subst k
          simp
        · have hgt : N < k := by omega
          have hne : N ≠ k := by omega
          have hnot : ¬ k < N + 1 := by omega
          simp [hlt, hnot, hne]

/-- Natural-number bit streams are finitary; `Nat.size` is an explicit bound. -/
theorem isFinitaryProgram_bitProgram (n : ℕ) : IsFinitaryProgram (bitProgram n) := by
  refine ⟨n.size, fun k hk => ?_⟩
  apply Nat.testBit_eq_false_of_lt
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by omega) hk)

/-- **Natural-image characterization.**  Finite support is not merely a local
prefix condition: it gives one natural number recovering the entire stream. -/
theorem isFinitaryProgram_iff_exists_bitProgram (ω : Program) :
    IsFinitaryProgram ω ↔ ∃ n : ℕ, bitProgram n = ω := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨prefixCode ω N, ?_⟩
    funext k
    by_cases hk : k < N
    · simp [bitProgram, testBit_prefixCode, hk]
    · have hNk : N ≤ k := by omega
      rw [hN k hNk]
      simp [bitProgram, testBit_prefixCode, hk]
  · rintro ⟨n, rfl⟩
    exact isFinitaryProgram_bitProgram n

/-- Equality of complete bit streams implies equality of their natural codes. -/
theorem bitProgram_injective : Injective bitProgram := by
  intro m n h
  apply Nat.eq_of_testBit_eq
  intro k
  exact congrFun h k

@[simp] theorem bitProgram_eq_zero_iff {n : ℕ} :
    bitProgram n = zeroProgram ↔ n = 0 := by
  constructor
  · intro h
    apply bitProgram_injective
    simpa using h
  · rintro rfl
    exact bitProgram_zero

/-- Positive natural-image characterization used by the pointwise modality. -/
theorem isPositiveFinitaryProgram_iff_exists_bitProgram (ω : Program) :
    IsPositiveFinitaryProgram ω ↔ ∃ n : ℕ, 0 < n ∧ bitProgram n = ω := by
  constructor
  · rintro ⟨hfin, hne⟩
    obtain ⟨n, hn⟩ := (isFinitaryProgram_iff_exists_bitProgram ω).mp hfin
    refine ⟨n, ?_, hn⟩
    by_contra hnpos
    have hn0 : n = 0 := by omega
    subst n
    exact hne (by simpa using hn.symm)
  · rintro ⟨n, hn, rfl⟩
    refine ⟨isFinitaryProgram_bitProgram n, ?_⟩
    intro hzero
    have : n = 0 := bitProgram_eq_zero_iff.mp hzero
    omega

/-- Universal finitary-box truth, with the same positive-input convention as
`BoxPointwise` in Level 3. -/
def BoxFinitary (P : Program → Prop) : Prop :=
  ∀ ω : Program, IsPositiveFinitaryProgram ω → P ω

/-- Pointwise truth on the binary programs of positive natural numbers. -/
def BoxPointwise (P : Program → Prop) : Prop :=
  ∀ n : ℕ, 0 < n → P (bitProgram n)

/-- **Finitary-box/pointwise equivalence.**  The proof is solely the natural
image characterization and involves no asymptotic-density inverse transfer. -/
theorem boxFinitary_iff_boxPointwise (P : Program → Prop) :
    BoxFinitary P ↔ BoxPointwise P := by
  constructor
  · intro h n hn
    exact h (bitProgram n)
      ((isPositiveFinitaryProgram_iff_exists_bitProgram (bitProgram n)).mpr
        ⟨n, hn, rfl⟩)
  · intro h ω hω
    obtain ⟨n, hn, rfl⟩ :=
      (isPositiveFinitaryProgram_iff_exists_bitProgram ω).mp hω
    exact h n hn

/-- A generic adapter for the coherent-2-adic component: any positive
natural-image characterization gives the same modal equivalence. -/
theorem boxFinitary_iff_boxPointwise_of_natImage
    {α : Type*} (encode : ℕ → α) (F : α → Prop)
    (himage : ∀ z : α, F z ↔ ∃ n : ℕ, 0 < n ∧ encode n = z)
    (P : α → Prop) :
    (∀ z : α, F z → P z) ↔ ∀ n : ℕ, 0 < n → P (encode n) := by
  constructor
  · intro h n hn
    exact h (encode n) ((himage (encode n)).mpr ⟨n, hn, rfl⟩)
  · intro h z hz
    obtain ⟨n, hn, rfl⟩ := (himage z).mp hz
    exact h n hn

/-- Excluding zero in `BoxFinitary` is necessary for equivalence with positive
pointwise quantification. -/
theorem all_finitary_box_is_stronger_than_positive_pointwise :
    let P : Program → Prop := fun ω => ω ≠ zeroProgram
    BoxPointwise P ∧ ¬ (∀ ω : Program, IsFinitaryProgram ω → P ω) := by
  dsimp only
  constructor
  · intro n hn hzero
    have : n = 0 := bitProgram_eq_zero_iff.mp hzero
    omega
  · intro h
    exact h zeroProgram ⟨0, fun _ _ => rfl⟩ rfl

/-- Number of true bits in a finite prefix. -/
def trueCount (ω : Program) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if ω k = true then 1 else 0

/-- Finite Cesàro frequency of true bits. -/
noncomputable def cesaroFrequency (ω : Program) (N : ℕ) : ℝ :=
  (trueCount ω N : ℝ) / (N : ℝ)

/-- Typicality at a specified asymptotic frequency. -/
def IsErgodicTypicalAt (ω : Program) (r : ℝ) : Prop :=
  Tendsto (cesaroFrequency ω) atTop (𝓝 r)

/-- Fair-binary-stream typicality, the frequency supplied by Birkhoff for the
fair Bernoulli shift. -/
def IsErgodicTypical (ω : Program) : Prop :=
  IsErgodicTypicalAt ω (1 / 2)

/-- Upper Cesàro frequency below a threshold, as in the Level 1 interface. -/
def HasUpperFrequencyBelow (ω : Program) (θ : ℝ) : Prop :=
  limsup (cesaroFrequency ω) atTop < θ

/-- Beyond a tail of false bits, adding new bits does not change the count. -/
theorem trueCount_eq_of_tail_false {ω : Program} {N M : ℕ} (hNM : N ≤ M)
    (hbound : ∀ k : ℕ, N ≤ k → ω k = false) :
    trueCount ω M = trueCount ω N := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hNM)
  intro k _hkM hkN
  have hNk : N ≤ k := Nat.le_of_not_gt (by simpa using hkN)
  rw [hbound k hNk]
  simp

/-- Finitary support makes the numerator eventually constant. -/
theorem trueCount_eventually_constant_of_finitary {ω : Program}
    (hω : IsFinitaryProgram ω) :
    ∃ C : ℕ, (fun M : ℕ => trueCount ω M) =ᶠ[atTop] fun _ => C := by
  obtain ⟨N, hN⟩ := hω
  refine ⟨trueCount ω N, ?_⟩
  filter_upwards [eventually_ge_atTop N] with M hM
  exact trueCount_eq_of_tail_false hM hN

/-- A finitary frequency is eventually the constant numerator divided by `N`. -/
theorem cesaroFrequency_eventually_eq {ω : Program} (hω : IsFinitaryProgram ω) :
    ∃ C : ℝ, (fun N : ℕ => C / (N : ℝ)) =ᶠ[atTop] cesaroFrequency ω := by
  obtain ⟨C, hC⟩ := trueCount_eventually_constant_of_finitary hω
  refine ⟨(C : ℝ), ?_⟩
  filter_upwards [hC] with M hM
  rw [cesaroFrequency, hM]

/-- The Cesàro frequency of every finitary program tends to zero. -/
theorem tendsto_cesaroFrequency_of_finitary {ω : Program}
    (hω : IsFinitaryProgram ω) : Tendsto (cesaroFrequency ω) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := cesaroFrequency_eventually_eq hω
  exact (tendsto_const_div_atTop_nhds_zero_nat C).congr' hC

/-- Closed limsup formula for a finitary program. -/
theorem limsup_cesaroFrequency_of_finitary {ω : Program}
    (hω : IsFinitaryProgram ω) : limsup (cesaroFrequency ω) atTop = 0 :=
  (tendsto_cesaroFrequency_of_finitary hω).limsup_eq

/-- Finitary programs satisfy every positive upper-frequency threshold. -/
theorem hasUpperFrequencyBelow_of_finitary {ω : Program}
    (hω : IsFinitaryProgram ω) {θ : ℝ} (hθ : 0 < θ) :
    HasUpperFrequencyBelow ω θ := by
  rw [HasUpperFrequencyBelow, limsup_cesaroFrequency_of_finitary hω]
  exact hθ

/-- The carry obstruction at any nonzero target frequency. -/
theorem not_isErgodicTypicalAt_of_finitary {ω : Program}
    (hω : IsFinitaryProgram ω) {r : ℝ} (hr : r ≠ 0) :
    ¬ IsErgodicTypicalAt ω r := by
  intro htyp
  have hzero := tendsto_cesaroFrequency_of_finitary hω
  have heq : r = 0 := tendsto_nhds_unique htyp hzero
  exact hr heq

/-- The exact fair-frequency form of the finitary carry obstruction. -/
def FinitaryCarryObstruction : Prop :=
  ∀ ω : Program, IsFinitaryProgram ω → ¬ IsErgodicTypical ω

/-- Finitary support and fair ergodic typicality are incompatible. -/
theorem finitaryCarryObstruction : FinitaryCarryObstruction := by
  intro ω hω
  exact not_isErgodicTypicalAt_of_finitary hω (by norm_num)

/-- The alternating stream is a concrete fair-typical, non-finitary program. -/
def alternatingProgram : Program := fun k => decide (k % 2 = 0)

@[simp] theorem trueCount_succ (ω : Program) (N : ℕ) :
    trueCount ω (N + 1) = trueCount ω N + (if ω N = true then 1 else 0) := by
  unfold trueCount
  rw [Finset.sum_range_succ]

/-- Exact alternating-prefix count; no approximation is hidden here. -/
theorem trueCount_alternatingProgram (N : ℕ) :
    trueCount alternatingProgram N = N / 2 + N % 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
      match N with
      | 0 => decide
      | 1 => decide
      | N + 2 =>
          rw [show N + 2 = (N + 1) + 1 by omega, trueCount_succ,
            show N + 1 = N + 1 by rfl, trueCount_succ, ih N (by omega)]
          by_cases hN : N % 2 = 0
          · have hN1 : (N + 1) % 2 = 1 := by omega
            simp [alternatingProgram, hN, hN1]
            omega
          · have hN0 : N % 2 = 1 := by omega
            have hN1 : (N + 1) % 2 = 0 := by omega
            simp [alternatingProgram, hN0, hN1]
            omega

/-- The floor-half ratio converges to one half. -/
theorem tendsto_nat_div_two :
    Tendsto (fun N : ℕ => ((N / 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hmod : Tendsto (fun N : ℕ => ((N % 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat (by omega)
  have hlim : Tendsto (fun N : ℕ => (1 - ((N % 2 : ℕ) : ℝ) / (N : ℝ)) / 2)
      atTop (𝓝 ((1 - 0) / 2)) := (tendsto_const_nhds.sub hmod).div_const 2
  have heq : (fun N : ℕ => (1 - ((N % 2 : ℕ) : ℝ) / (N : ℝ)) / 2) =ᶠ[atTop]
      (fun N : ℕ => ((N / 2 : ℕ) : ℝ) / (N : ℝ)) := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hreal : (2 : ℝ) * (N / 2 : ℕ) + (N % 2 : ℕ) = N := by
      exact_mod_cast Nat.div_add_mod N 2
    have hq : ((N / 2 : ℕ) : ℝ) = ((N : ℝ) - ((N % 2 : ℕ) : ℝ)) / 2 := by
      apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
      nlinarith
    rw [hq]
    field_simp
  simpa only [sub_zero] using hlim.congr' heq

/-- The alternating program is ergodic-typical in the precise Cesàro sense. -/
theorem alternating_isErgodicTypical : IsErgodicTypical alternatingProgram := by
  unfold IsErgodicTypical IsErgodicTypicalAt
  have hmod : Tendsto (fun N : ℕ => ((N % 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat (by omega)
  have ht := tendsto_nat_div_two.add hmod
  rw [add_zero] at ht
  exact ht.congr' (Filter.Eventually.of_forall fun N => by
    rw [cesaroFrequency, trueCount_alternatingProgram]
    push_cast
    ring)

/-- Typicality and finitariness are both inhabited, but disjoint. -/
theorem alternating_not_isFinitaryProgram : ¬ IsFinitaryProgram alternatingProgram := by
  intro hfin
  exact finitaryCarryObstruction alternatingProgram hfin alternating_isErgodicTypical

theorem exists_isErgodicTypical_not_isFinitaryProgram :
    ∃ ω : Program, IsErgodicTypical ω ∧ ¬ IsFinitaryProgram ω :=
  ⟨alternatingProgram, alternating_isErgodicTypical, alternating_not_isFinitaryProgram⟩

/-- A generic pointwise threshold-to-descent assertion for a deterministic map
and an arbitrary binary observable.  This is an interface, not a hypothesis
asserted by this file. -/
def PointwiseThresholdDescent (T : ℕ → ℕ) (observable : ℕ → Program) (θ : ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → HasUpperFrequencyBelow (observable n) θ →
    ∃ N : ℕ, 0 < N ∧ T^[N] n < n

/-- Every natural binary program meets the threshold `1`. -/
theorem hasUpperFrequencyBelow_one_bitProgram (n : ℕ) :
    HasUpperFrequencyBelow (bitProgram n) 1 :=
  hasUpperFrequencyBelow_of_finitary (isFinitaryProgram_bitProgram n) (by norm_num)

/-- **No dynamical descent from carry information alone.**  With the identity
map and its natural binary observable, every input has upper frequency zero,
yet no positive iterate strictly descends.  This is a countermodel to the
universal bridge, not a counterexample to a Collatz-specific hypothesis. -/
theorem not_universal_carry_to_pointwiseThresholdDescent :
    ¬ (∀ (T : ℕ → ℕ) (observable : ℕ → Program) (θ : ℝ),
      PointwiseThresholdDescent T observable θ) := by
  intro H
  have hdesc := H id bitProgram 1 2 (by norm_num)
    (hasUpperFrequencyBelow_one_bitProgram 2)
  obtain ⟨N, hN, hlt⟩ := hdesc
  simp only [iterate_id, id_eq] at hlt
  omega

/-- In particular, an inhabited `FinitaryCarryObstruction` is not by itself the
separate low-frequency-to-descent interface required in Level 1. -/
theorem carryObstruction_and_countermodel_to_universal_descent :
    FinitaryCarryObstruction ∧
      ¬ PointwiseThresholdDescent id bitProgram 1 := by
  refine ⟨finitaryCarryObstruction, ?_⟩
  intro hdesc
  obtain ⟨N, hN, hlt⟩ := hdesc 2 (by norm_num)
    (hasUpperFrequencyBelow_one_bitProgram 2)
  simp only [iterate_id, id_eq] at hlt
  omega

end CollatzLevel4Finitary

#print axioms CollatzLevel4Finitary.prefixCode_zero
#print axioms CollatzLevel4Finitary.bitProgram_zero
#print axioms CollatzLevel4Finitary.testBit_prefixCode
#print axioms CollatzLevel4Finitary.isFinitaryProgram_bitProgram
#print axioms CollatzLevel4Finitary.isFinitaryProgram_iff_exists_bitProgram
#print axioms CollatzLevel4Finitary.bitProgram_injective
#print axioms CollatzLevel4Finitary.bitProgram_eq_zero_iff
#print axioms CollatzLevel4Finitary.isPositiveFinitaryProgram_iff_exists_bitProgram
#print axioms CollatzLevel4Finitary.boxFinitary_iff_boxPointwise
#print axioms CollatzLevel4Finitary.boxFinitary_iff_boxPointwise_of_natImage
#print axioms CollatzLevel4Finitary.all_finitary_box_is_stronger_than_positive_pointwise
#print axioms CollatzLevel4Finitary.trueCount_eq_of_tail_false
#print axioms CollatzLevel4Finitary.trueCount_eventually_constant_of_finitary
#print axioms CollatzLevel4Finitary.cesaroFrequency_eventually_eq
#print axioms CollatzLevel4Finitary.tendsto_cesaroFrequency_of_finitary
#print axioms CollatzLevel4Finitary.limsup_cesaroFrequency_of_finitary
#print axioms CollatzLevel4Finitary.hasUpperFrequencyBelow_of_finitary
#print axioms CollatzLevel4Finitary.not_isErgodicTypicalAt_of_finitary
#print axioms CollatzLevel4Finitary.finitaryCarryObstruction
#print axioms CollatzLevel4Finitary.trueCount_succ
#print axioms CollatzLevel4Finitary.trueCount_alternatingProgram
#print axioms CollatzLevel4Finitary.tendsto_nat_div_two
#print axioms CollatzLevel4Finitary.alternating_isErgodicTypical
#print axioms CollatzLevel4Finitary.alternating_not_isFinitaryProgram
#print axioms CollatzLevel4Finitary.exists_isErgodicTypical_not_isFinitaryProgram
#print axioms CollatzLevel4Finitary.hasUpperFrequencyBelow_one_bitProgram
#print axioms CollatzLevel4Finitary.not_universal_carry_to_pointwiseThresholdDescent
#print axioms CollatzLevel4Finitary.carryObstruction_and_countermodel_to_universal_descent
