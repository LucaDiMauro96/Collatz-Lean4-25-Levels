/-
Copyright (c) 2026.
Released under Apache 2.0 license.

Fair Bernoulli measures on binary sequence spaces, with explicit cylinder
masses, invariance under the one-sided shift, and the almost-everywhere
frequency theorem obtained from the strong law of large numbers.
-/
import Mathlib

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology

namespace CollatzDeltaErgodic

/-- The symbolic space of binary sequences. -/
abbrev SymbolSpace := ℕ → Bool

/-- The one-sided shift on binary sequences. -/
def shift (ω : SymbolSpace) : SymbolSpace := fun k => ω (Nat.succ k)

/-- The fair coin, regarded as a probability measure on `Bool`. -/
noncomputable def fairCoin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- The fair Bernoulli product measure on binary sequences. -/
noncomputable def bernMeasure : Measure SymbolSpace :=
  Measure.infinitePi (fun _ => fairCoin)

instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

instance : IsProbabilityMeasure bernMeasure := by
  unfold bernMeasure
  infer_instance

@[simp] lemma fairCoin_apply_singleton (b : Bool) :
    fairCoin {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fairCoin]

/-- The indicator of `true`, as a real-valued observable on one bit. -/
def bitValue (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma fairCoin_integral_bitValue :
    ∫ b, bitValue b ∂fairCoin = 1 / 2 := by
  simp [fairCoin, bitValue, PMF.integral_eq_sum]

/-- The cylinder determined by a binary word on the coordinates `0, …, k-1`. -/
def cylinder {k : ℕ} (w : Fin k → Bool) : Set SymbolSpace :=
  {ω | ∀ i : Fin k, ω i = w i}

/-- An explicit finite box presentation of a prefix cylinder. -/
lemma cylinder_eq_pi {k : ℕ} (w : Fin k → Bool) :
    cylinder w = (Finset.range k : Set ℕ).pi
      (fun i => if h : i < k then {w ⟨i, h⟩} else Set.univ) := by
  ext ω
  constructor
  · intro hω i hi
    have hi' : i < k := by simpa using hi
    simp only [dif_pos hi']
    exact hω ⟨i, hi'⟩
  · intro hω i
    have hi : (i : ℕ) ∈ (Finset.range k : Set ℕ) := by simp
    have := hω (i : ℕ) hi
    simpa [i.isLt] using this

lemma measurableSet_cylinder {k : ℕ} (w : Fin k → Bool) :
    MeasurableSet (cylinder w) := by
  rw [cylinder_eq_pi]
  exact MeasurableSet.pi (Finset.range k).countable_toSet (fun _ _ => by measurability)

/-- Every length-`k` prefix cylinder has mass `(1/2)^k`. -/
@[simp] lemma bernMeasure_cylinder {k : ℕ} (w : Fin k → Bool) :
    bernMeasure (cylinder w) = (1 / 2 : ℝ≥0∞)^k := by
  rw [cylinder_eq_pi, bernMeasure, Measure.infinitePi_pi]
  · calc
      (∏ i ∈ Finset.range k, fairCoin
          (if h : i < k then {w ⟨i, h⟩} else Set.univ)) =
          ∏ _i ∈ Finset.range k, (2 : ℝ≥0∞)⁻¹ := by
        apply Finset.prod_congr rfl
        intro i hi
        have hi' : i < k := by simpa using hi
        simp [hi']
      _ = (1 / 2 : ℝ≥0∞)^k := by simp [one_div]
  · intro i hi
    split_ifs <;> measurability

/-- A bijective finite prefix code has exactly one residue in each cylinder. -/
lemma card_prefix_fiber_eq_one {k : ℕ} (code : Fin (2^k) → (Fin k → Bool))
    (hcode : Function.Bijective code) (w : Fin k → Bool) :
    (Finset.univ.filter fun n => code n = w).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  obtain ⟨n, hn⟩ := hcode.surjective w
  refine ⟨n, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hm
    exact hcode.injective (hm.trans hn.symm)
  · rintro rfl
    exact hn

/-- Conditional finite-to-symbolic bridge: a bijective prefix code on the
`2^k` residues gives exactly the fair-cylinder probability. -/
theorem finitePrefix_fraction_eq_cylinder {k : ℕ}
    (code : Fin (2^k) → (Fin k → Bool)) (hcode : Function.Bijective code)
    (w : Fin k → Bool) :
    ((Finset.univ.filter fun n => code n = w).card : ℝ≥0∞) / (2^k : ℝ≥0∞) =
      bernMeasure (cylinder w) := by
  rw [card_prefix_fiber_eq_one code hcode w, bernMeasure_cylinder]
  simpa [one_div] using (ENNReal.inv_pow (a := (2 : ℝ≥0∞)) (n := k))

/-- Range-form interface for the modular parity-prefix theorem: one residue
per word identifies the uniform finite fraction with the cylinder mass. -/
theorem rangePrefix_fraction_eq_cylinder_of_card {k : ℕ}
    (code : ℕ → (Fin k → Bool)) (w : Fin k → Bool)
    (hcard : ((Finset.range (2^k)).filter fun n => code n = w).card = 1) :
    (((Finset.range (2^k)).filter fun n => code n = w).card : ℝ≥0∞) /
        (2^k : ℝ≥0∞) = bernMeasure (cylinder w) := by
  rw [hcard, bernMeasure_cylinder]
  simpa [one_div] using (ENNReal.inv_pow (a := (2 : ℝ≥0∞)) (n := k))

/-- The shift preserves the fair Bernoulli product measure. -/
lemma measurePreserving_shift : MeasurePreserving shift bernMeasure bernMeasure where
  measurable := by
    exact measurable_pi_lambda shift (fun i => measurable_pi_apply (Nat.succ i))
  map_eq := by
    change Measure.map (fun (ω : SymbolSpace) (i : ℕ) => ω (Nat.succ i))
      (Measure.infinitePi (fun _ => fairCoin)) = Measure.infinitePi (fun _ => fairCoin)
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ => fairCoin) (f := Nat.succ) Nat.succ_injective

/-- The real indicator of the bit in coordinate `i`. -/
def coordinateIndicator (i : ℕ) (ω : SymbolSpace) : ℝ := bitValue (ω i)

lemma measurable_bitValue : Measurable bitValue := Measurable.of_discrete

lemma measurable_coordinateIndicator (i : ℕ) : Measurable (coordinateIndicator i) :=
  measurable_bitValue.comp (measurable_pi_apply i)

lemma integrable_coordinateIndicator (i : ℕ) :
    Integrable (coordinateIndicator i) bernMeasure := by
  apply Integrable.of_bound (measurable_coordinateIndicator i).aestronglyMeasurable 1
  filter_upwards [] with ω
  cases h : ω i <;> simp [coordinateIndicator, bitValue, h]

lemma identDistrib_eval (i j : ℕ) :
    IdentDistrib (fun ω : SymbolSpace => ω i) (fun ω : SymbolSpace => ω j)
      bernMeasure bernMeasure where
  aemeasurable_fst := (measurable_pi_apply i).aemeasurable
  aemeasurable_snd := (measurable_pi_apply j).aemeasurable
  map_eq := by simp [bernMeasure, Measure.infinitePi_map_eval]

lemma identDistrib_coordinateIndicator (i j : ℕ) :
    IdentDistrib (coordinateIndicator i) (coordinateIndicator j) bernMeasure bernMeasure := by
  change IdentDistrib (fun ω : SymbolSpace => bitValue (ω i))
    (fun ω : SymbolSpace => bitValue (ω j)) bernMeasure bernMeasure
  simpa only [Function.comp_def] using
    (identDistrib_eval i j).comp measurable_bitValue

lemma iIndepFun_coordinates :
    iIndepFun (fun i (ω : SymbolSpace) => ω i) bernMeasure := by
  simpa [bernMeasure] using
    (ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ => fairCoin) (X := fun _ => id) (fun _ => measurable_id))

lemma iIndepFun_coordinateIndicator :
    iIndepFun coordinateIndicator bernMeasure := by
  change iIndepFun (fun i (ω : SymbolSpace) => bitValue (ω i)) bernMeasure
  simpa only [Function.comp_def] using
    iIndepFun_coordinates.comp (fun _ => bitValue) (fun _ => measurable_bitValue)

lemma integral_coordinateIndicator_zero :
    ∫ ω, coordinateIndicator 0 ω ∂bernMeasure = 1 / 2 := by
  have hmap : Measure.map (fun ω : SymbolSpace => ω 0) bernMeasure = fairCoin := by
    simp [bernMeasure, Measure.infinitePi_map_eval]
  calc
    (∫ ω, coordinateIndicator 0 ω ∂bernMeasure) =
        ∫ b, bitValue b ∂Measure.map (fun ω : SymbolSpace => ω 0) bernMeasure :=
      (MeasureTheory.integral_map (measurable_pi_apply 0).aemeasurable
        measurable_bitValue.aestronglyMeasurable).symm
    _ = ∫ b, bitValue b ∂fairCoin := by rw [hmap]
    _ = 1 / 2 := fairCoin_integral_bitValue

/-- Almost surely, the empirical frequency of `true` coordinates tends to `1/2`.
This is proved by Etemadi's strong law, not by an unformalized appeal to Birkhoff. -/
theorem ae_tendsto_coordinate_average :
    ∀ᵐ ω ∂bernMeasure,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, coordinateIndicator i ω) / n)
        atTop (𝓝 (1 / 2)) := by
  rw [← integral_coordinateIndicator_zero]
  exact ProbabilityTheory.strong_law_ae_real coordinateIndicator
    (integrable_coordinateIndicator 0)
    (fun _ _ hij => iIndepFun_coordinateIndicator.indepFun hij)
    (fun i => identDistrib_coordinateIndicator i 0)

/-- Compatibility of the shift with prefix constraints. -/
lemma shift_preimage_cylinder {k : ℕ} (w : Fin k → Bool) :
    shift ⁻¹' cylinder w = {ω | ∀ i : Fin k, ω (Nat.succ (i : ℕ)) = w i} := by
  rfl

@[simp] lemma bernMeasure_shift_preimage_cylinder {k : ℕ} (w : Fin k → Bool) :
    bernMeasure (shift ⁻¹' cylinder w) = (1 / 2 : ℝ≥0∞)^k := by
  rw [measurePreserving_shift.measure_preimage
    (measurableSet_cylinder w).nullMeasurableSet, bernMeasure_cylinder]

@[simp] lemma shift_iterate_apply (i n : ℕ) (ω : SymbolSpace) :
    (shift^[i] ω) n = ω (n + i) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
      simp [Function.iterate_succ_apply', shift, ih, Nat.succ_eq_add_one,
        Nat.add_comm, Nat.add_left_comm]

lemma coordinateIndicator_eq_orbit (i : ℕ) (ω : SymbolSpace) :
    coordinateIndicator i ω = coordinateIndicator 0 (shift^[i] ω) := by
  simp only [coordinateIndicator, shift_iterate_apply, Nat.zero_add]

lemma birkhoffAverage_eq_coordinate_average (n : ℕ) (ω : SymbolSpace) :
    birkhoffAverage ℝ shift (coordinateIndicator 0) n ω =
      (∑ i ∈ Finset.range n, coordinateIndicator i ω) / n := by
  simp only [birkhoffAverage, birkhoffSum, ← coordinateIndicator_eq_orbit,
    smul_eq_mul, div_eq_inv_mul]

/-- Almost every binary sequence has Birkhoff frequency `1/2` for its first bit.
No assertion about Collatz stopping times or asymptotic density is made here. -/
theorem ae_tendsto_birkhoffAverage :
    ∀ᵐ ω ∂bernMeasure,
      Tendsto (fun n : ℕ => birkhoffAverage ℝ shift (coordinateIndicator 0) n ω)
        atTop (𝓝 (1 / 2)) := by
  filter_upwards [ae_tendsto_coordinate_average] with ω hω
  exact Tendsto.congr' (Eventually.of_forall fun n =>
    (birkhoffAverage_eq_coordinate_average n ω).symm) hω

end CollatzDeltaErgodic

#print axioms CollatzDeltaErgodic.fairCoin_apply_singleton
#print axioms CollatzDeltaErgodic.fairCoin_integral_bitValue
#print axioms CollatzDeltaErgodic.cylinder_eq_pi
#print axioms CollatzDeltaErgodic.measurableSet_cylinder
#print axioms CollatzDeltaErgodic.bernMeasure_cylinder
#print axioms CollatzDeltaErgodic.card_prefix_fiber_eq_one
#print axioms CollatzDeltaErgodic.finitePrefix_fraction_eq_cylinder
#print axioms CollatzDeltaErgodic.rangePrefix_fraction_eq_cylinder_of_card
#print axioms CollatzDeltaErgodic.measurePreserving_shift
#print axioms CollatzDeltaErgodic.measurable_bitValue
#print axioms CollatzDeltaErgodic.measurable_coordinateIndicator
#print axioms CollatzDeltaErgodic.integrable_coordinateIndicator
#print axioms CollatzDeltaErgodic.identDistrib_eval
#print axioms CollatzDeltaErgodic.identDistrib_coordinateIndicator
#print axioms CollatzDeltaErgodic.iIndepFun_coordinates
#print axioms CollatzDeltaErgodic.iIndepFun_coordinateIndicator
#print axioms CollatzDeltaErgodic.integral_coordinateIndicator_zero
#print axioms CollatzDeltaErgodic.ae_tendsto_coordinate_average
#print axioms CollatzDeltaErgodic.shift_preimage_cylinder
#print axioms CollatzDeltaErgodic.bernMeasure_shift_preimage_cylinder
#print axioms CollatzDeltaErgodic.shift_iterate_apply
#print axioms CollatzDeltaErgodic.coordinateIndicator_eq_orbit
#print axioms CollatzDeltaErgodic.birkhoffAverage_eq_coordinate_average
#print axioms CollatzDeltaErgodic.ae_tendsto_birkhoffAverage
