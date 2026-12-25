import Mathlib

/-!
# Finite accelerated-Collatz parity vectors

This file proves the finite Terras encoding: the first `k` parity bits of the
accelerated Collatz orbit determine and are determined by the residue modulo
`2^k`.  No Collatz convergence assertion is used or proved.
-/

namespace CollatzDeltaErgodic

/-- The accelerated Collatz map: divide an even input by two, and send an odd
input `n` to `(3*n+1)/2`. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The parity bit of a natural number. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The infinite accelerated parity vector. -/
def parityVector (n : ℕ) : ℕ → Bool :=
  fun k => oddBit (acceleratedStep^[k] n)

/-- The first `k` bits of the accelerated parity vector. -/
def parityPrefix (k n : ℕ) : Fin k → Bool :=
  fun j => oddBit (acceleratedStep^[j.val] n)

@[simp] lemma oddBit_eq_decide (n : ℕ) :
    oddBit n = decide (n % 2 = 1) := rfl

@[simp] lemma parityPrefix_zero (n : ℕ) :
    parityPrefix 0 n = Fin.elim0 := by
  funext j
  exact Fin.elim0 j

lemma parityPrefix_apply_zero (k n : ℕ) :
    parityPrefix (k + 1) n 0 = oddBit n := by
  simp [parityPrefix]

lemma parityPrefix_apply_succ (k n : ℕ) (j : Fin k) :
    parityPrefix (k + 1) n j.succ = parityPrefix k (acceleratedStep n) j := by
  simp [parityPrefix, Function.iterate_succ_apply]

lemma parityPrefix_succ (k n : ℕ) :
    parityPrefix (k + 1) n =
      Fin.cons (oddBit n) (parityPrefix k (acceleratedStep n)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [parityPrefix_apply_zero]
  · simp [parityPrefix_apply_succ]

/-- The accelerated step descends a congruence modulo `2*M` to a congruence
modulo `M`. -/
lemma acceleratedStep_modEq_of_modEq_two_mul {n m M : ℕ}
    (h : n ≡ m [MOD 2 * M]) :
    acceleratedStep n ≡ acceleratedStep m [MOD M] := by
  have hpar : n % 2 = m % 2 := h.of_mul_right M
  by_cases hn : n % 2 = 0
  · have hm : m % 2 = 0 := hpar ▸ hn
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hn),
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hm)] using h
  · have hm : m % 2 ≠ 0 := by simpa [hpar] using hn
    have hn1 : n % 2 = 1 := by omega
    have hm1 : m % 2 = 1 := by omega
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h.mul_left 3 |>.add_right 1

/-- A converse descent lemma, specialized to powers of two.  Equality of the
input parity bits and of the accelerated steps modulo `2^k` yields equality of
the inputs modulo `2^(k+1)`. -/
lemma modEq_two_pow_succ_of_acceleratedStep_modEq {n m k : ℕ}
    (hpar : n % 2 = m % 2)
    (h : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k]) :
    n ≡ m [MOD 2 ^ (k + 1)] := by
  have hcop23 : Nat.Coprime 2 3 := by norm_num [Nat.Coprime]
  have hcop : Nat.Coprime (2 * 2 ^ k) 3 :=
    hcop23.mul_left (hcop23.pow_left k)
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  by_cases hn : n % 2 = 0
  · have hm : m % 2 = 0 := hpar ▸ hn
    have h' := h.mul_left' 2
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hn),
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hm)] using h'
  · have hm : m % 2 ≠ 0 := by simpa [hpar] using hn
    have hn1 : n % 2 = 1 := by omega
    have hm1 : m % 2 = 1 := by omega
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    have h' := h.mul_left' 2
    have h3 : 3 * n + 1 ≡ 3 * m + 1 [MOD 2 * 2 ^ k] := by
      simpa [acceleratedStep, hn, hm,
        Nat.two_mul_div_two_of_even hnEven,
        Nat.two_mul_div_two_of_even hmEven] using h'
    exact Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 h3)


/-- Reducing modulo `2^k` does not change the first `k` accelerated parity
bits. -/
lemma parityPrefix_mod (k n : ℕ) :
    parityPrefix k (n % 2 ^ k) = parityPrefix k n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      have hmod : n % 2 ^ (k + 1) ≡ n [MOD 2 ^ (k + 1)] :=
        Nat.mod_modEq n (2 ^ (k + 1))
      have hmod' : n % 2 ^ (k + 1) ≡ n [MOD 2 * 2 ^ k] := by
        simpa [Nat.pow_succ, Nat.mul_comm] using hmod
      have hstep : acceleratedStep (n % 2 ^ (k + 1)) ≡
          acceleratedStep n [MOD 2 ^ k] :=
        acceleratedStep_modEq_of_modEq_two_mul hmod'
      have htail : parityPrefix k (acceleratedStep (n % 2 ^ (k + 1))) =
          parityPrefix k (acceleratedStep n) := by
        rw [← ih (acceleratedStep (n % 2 ^ (k + 1))),
          ← ih (acceleratedStep n)]
        exact congrArg (parityPrefix k) hstep
      have hpar : (n % 2 ^ (k + 1)) % 2 = n % 2 :=
        hmod'.of_mul_right (2 ^ k)
      rw [parityPrefix_succ, parityPrefix_succ, htail]
      simp [oddBit, hpar]

/-- Congruent inputs modulo `2^k` have the same accelerated parity prefix. -/
lemma parityPrefix_eq_of_modEq {k n m : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    parityPrefix k n = parityPrefix k m := by
  rw [← parityPrefix_mod k n, ← parityPrefix_mod k m]
  exact congrArg (parityPrefix k) h

/-- On the canonical representatives `0, ..., 2^k-1`, the accelerated parity
prefix is injective. -/
lemma parityPrefix_fin_injective (k : ℕ) :
    Function.Injective (fun n : Fin (2 ^ k) => parityPrefix k n.val) := by
  induction k with
  | zero =>
      intro a b _
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      simp only [Nat.pow_zero] at ha hb
      omega
  | succ k ih =>
      intro a b hab
      apply Fin.ext
      have hheadBool : oddBit a.val = oddBit b.val := by
        have h := congrFun hab 0
        simpa [parityPrefix_apply_zero] using h
      have hpar : a.val % 2 = b.val % 2 := by
        have h := decide_eq_decide.mp hheadBool
        have ha := Nat.mod_two_eq_zero_or_one a.val
        have hb := Nat.mod_two_eq_zero_or_one b.val
        omega
      have htail : parityPrefix k (acceleratedStep a.val) =
          parityPrefix k (acceleratedStep b.val) := by
        funext j
        have h := congrFun hab j.succ
        simpa [parityPrefix_apply_succ] using h
      have htailMod : parityPrefix k (acceleratedStep a.val % 2 ^ k) =
          parityPrefix k (acceleratedStep b.val % 2 ^ k) := by
        simpa only [parityPrefix_mod] using htail
      let a' : Fin (2 ^ k) :=
        ⟨acceleratedStep a.val % 2 ^ k,
          Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      let b' : Fin (2 ^ k) :=
        ⟨acceleratedStep b.val % 2 ^ k,
          Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      have ha'b' : a' = b' := ih htailMod
      have hstep : acceleratedStep a.val ≡ acceleratedStep b.val [MOD 2 ^ k] :=
        congrArg Fin.val ha'b'
      have hmod : a.val ≡ b.val [MOD 2 ^ (k + 1)] :=
        modEq_two_pow_succ_of_acceleratedStep_modEq hpar hstep
      exact hmod.eq_of_lt_of_lt a.isLt b.isLt

/-- Two natural numbers have the same length-`k` accelerated parity prefix
if and only if they are congruent modulo `2^k`. -/
lemma parityPrefix_eq_iff_modEq {k n m : ℕ} :
    parityPrefix k n = parityPrefix k m ↔ n ≡ m [MOD 2 ^ k] := by
  constructor
  · intro h
    let a : Fin (2 ^ k) := ⟨n % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let b : Fin (2 ^ k) := ⟨m % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    have hab : a = b := by
      apply parityPrefix_fin_injective k
      simpa only [a, b, parityPrefix_mod] using h
    exact congrArg Fin.val hab
  · exact parityPrefix_eq_of_modEq

/-- The finite parity-prefix map is bijective. -/
lemma parityPrefix_fin_bijective (k : ℕ) :
    Function.Bijective (fun n : Fin (2 ^ k) => parityPrefix k n.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨parityPrefix_fin_injective k, ?_⟩
  simp

/-- The finite Terras equivalence between residues and binary words. -/
noncomputable def parityPrefixFinEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (parityPrefix_fin_bijective k)

@[simp] lemma parityPrefixFinEquiv_apply (k : ℕ) (n : Fin (2 ^ k)) :
    parityPrefixFinEquiv k n = parityPrefix k n.val := rfl

/-- Every binary word of length `k` has a unique representative modulo `2^k`. -/
lemma exists_unique_parityPrefix (k : ℕ) (w : Fin k → Bool) :
    ∃! n : Fin (2 ^ k), parityPrefix k n.val = w := by
  exact (parityPrefixFinEquiv k).bijective.existsUnique w


/-- The accelerated parity prefix read on a residue modulo `2^k`. -/
def zmodPrefix (k : ℕ) (x : ZMod (2 ^ k)) : Fin k → Bool :=
  parityPrefix k x.val

/-- On a canonical natural representative, `zmodPrefix` is the ordinary
parity prefix. -/
lemma zmodPrefix_natCast (k n : ℕ) :
    zmodPrefix k (n : ZMod (2 ^ k)) = parityPrefix k n := by
  unfold zmodPrefix
  rw [ZMod.val_natCast, parityPrefix_mod]

/-- The prefix map on `ZMod (2^k)` is injective. -/
lemma zmodPrefix_injective (k : ℕ) : Function.Injective (zmodPrefix k) := by
  letI : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)⟩
  intro x y hxy
  apply ZMod.val_injective (2 ^ k)
  let x' : Fin (2 ^ k) := ⟨x.val, ZMod.val_lt x⟩
  let y' : Fin (2 ^ k) := ⟨y.val, ZMod.val_lt y⟩
  have hfin : x' = y' := parityPrefix_fin_injective k hxy
  exact congrArg Fin.val hfin

/-- The prefix map on `ZMod (2^k)` is bijective. -/
lemma zmodPrefix_bijective (k : ℕ) : Function.Bijective (zmodPrefix k) := by
  letI : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)⟩
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨zmodPrefix_injective k, ?_⟩
  simp [ZMod.card]

/-- Gauss's finite modular form of the Terras encoding: residues modulo `2^k`
are equivalently binary words of length `k`. -/
noncomputable def parityPrefixZModEquiv (k : ℕ) :
    ZMod (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (zmodPrefix_bijective k)

@[simp] lemma parityPrefixZModEquiv_apply (k : ℕ) (x : ZMod (2 ^ k)) :
    parityPrefixZModEquiv k x = zmodPrefix k x := rfl

lemma zmodPrefix_eq_iff {k : ℕ} {x y : ZMod (2 ^ k)} :
    zmodPrefix k x = zmodPrefix k y ↔ x = y := by
  constructor
  · intro h
    apply zmodPrefix_injective k
    exact h
  · intro h
    rw [h]

/-- Exactly one integer in `0, ..., 2^k-1` realizes a prescribed binary word. -/
lemma card_range_parityPrefix_eq (k : ℕ) (w : Fin k → Bool) :
    ((Finset.range (2 ^ k)).filter (fun n => parityPrefix k n = w)).card = 1 := by
  classical
  obtain ⟨n, hn, hunique⟩ := exists_unique_parityPrefix k w
  rw [Finset.card_eq_one]
  refine ⟨n.val, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · intro hm
    have hmn : (⟨m, hm.1⟩ : Fin (2 ^ k)) = n := hunique _ hm.2
    exact congrArg Fin.val hmn
  · intro h
    subst m
    exact ⟨n.isLt, hn⟩


/-- Under the uniform choice from `0, ..., 2^k-1`, each length-`k` parity
word has exact probability `(1/2)^k`. -/
lemma uniform_parityPrefix_probability (k : ℕ) (w : Fin k → Bool) :
    (((Finset.range (2 ^ k)).filter
      (fun n => parityPrefix k n = w)).card : ℚ) / (2 ^ k : ℕ) =
      (1 / 2 : ℚ) ^ k := by
  rw [card_range_parityPrefix_eq]
  norm_num [div_pow]

end CollatzDeltaErgodic


/-
Copyright (c) 2026.
Released under Apache 2.0 license.

Fair Bernoulli measures on binary sequence spaces, with explicit cylinder
masses, invariance under the one-sided shift, and the almost-everywhere
frequency theorem obtained from the strong law of large numbers.
-/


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



namespace CollatzDeltaErgodic

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] lemma acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

lemma acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

lemma acceleratedStep_cast_even {n : ℕ} (h : n % 2 = 0) :
    (acceleratedStep n : ℝ) = (n : ℝ) / 2 := by
  rw [acceleratedStep, if_pos h, Nat.cast_div_charZero (show 2 ∣ n by omega)]
  norm_num

lemma acceleratedStep_cast_odd {n : ℕ} (h : n % 2 = 1) :
    (acceleratedStep n : ℝ) = (3 * (n : ℝ) + 1) / 2 := by
  have hne : ¬ n % 2 = 0 := by omega
  rw [acceleratedStep, if_neg hne,
    Nat.cast_div_charZero (show 2 ∣ 3 * n + 1 by omega)]
  push_cast
  ring

lemma acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : n % 2 = 0
  · rw [acceleratedStep, if_pos h]
    omega
  · have ho : n % 2 = 1 := by omega
    rw [acceleratedStep, if_neg h]
    omega

lemma log_acceleratedStep_even {n : ℕ} (hn : 1 ≤ n) (h : n % 2 = 0) :
    Real.log (acceleratedStep n : ℝ) - Real.log n = -Real.log 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [acceleratedStep_cast_even h, Real.log_div hn0 (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- The one-step estimate used for Terras density: an odd step starting at
`n ≥ 2` multiplies `n` by at most `7/4`, while an even step halves it. -/
lemma log_acceleratedStep_sub_log_le_seven {n : ℕ} (hn : 2 ≤ n) :
    Real.log (acceleratedStep n : ℝ) - Real.log n ≤
      bitValue (oddBit n) * Real.log (7 / 2) - Real.log 2 := by
  have hn1 : 1 ≤ n := by omega
  by_cases h : n % 2 = 0
  · rw [log_acceleratedStep_even hn1 h]
    simp [oddBit, bitValue, h]
  · have ho : n % 2 = 1 := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hstepPos : (0 : ℝ) < acceleratedStep n := by
      exact_mod_cast acceleratedStep_pos (show 0 < n by omega)
    have hle : (acceleratedStep n : ℝ) ≤ (7 / 2 : ℝ) * ((n : ℝ) / 2) := by
      rw [acceleratedStep_cast_odd ho]
      linarith
    have hlog := Real.log_le_log hstepPos hle
    rw [Real.log_mul (by norm_num : (7 / 2 : ℝ) ≠ 0)
      (div_ne_zero (ne_of_gt hnR) (by norm_num : (2 : ℝ) ≠ 0)),
      Real.log_div (ne_of_gt hnR) (by norm_num : (2 : ℝ) ≠ 0)] at hlog
    have hbit : bitValue (oddBit n) = 1 := by simp [oddBit, bitValue, ho]
    rw [hbit]
    simp only [one_mul]
    linarith

/-- The real number of odd bits in the first `N` positions of an orbit. -/
noncomputable def prefixOddSum (n N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, bitValue (oddBit (acceleratedOrbit n k))

/-- No strict descent occurs at any time at most `N`. -/
def NoEarlyDescent (n N : ℕ) : Prop :=
  ∀ k ≤ N, n ≤ acceleratedOrbit n k

lemma log_orbit_sub_log_le_seven {n N : ℕ} (hn : 2 ≤ n)
    (hbad : NoEarlyDescent n N) :
    Real.log (acceleratedOrbit n N : ℝ) - Real.log n ≤
      prefixOddSum n N * Real.log (7 / 2) - (N : ℝ) * Real.log 2 := by
  induction N with
  | zero => simp [prefixOddSum]
  | succ N ih =>
      have hbadN : NoEarlyDescent n N := by
        intro k hk
        exact hbad k (hk.trans (Nat.le_succ N))
      have hiter : 2 ≤ acceleratedOrbit n N :=
        hn.trans (hbad N (Nat.le_succ N))
      have hstep := log_acceleratedStep_sub_log_le_seven hiter
      have hbound := ih hbadN
      rw [acceleratedOrbit_succ]
      calc
        Real.log (acceleratedStep (acceleratedOrbit n N) : ℝ) - Real.log n =
            (Real.log (acceleratedStep (acceleratedOrbit n N) : ℝ) -
              Real.log (acceleratedOrbit n N : ℝ)) +
            (Real.log (acceleratedOrbit n N : ℝ) - Real.log n) := by ring
        _ ≤ (bitValue (oddBit (acceleratedOrbit n N)) * Real.log (7 / 2) -
              Real.log 2) +
            (prefixOddSum n N * Real.log (7 / 2) - (N : ℝ) * Real.log 2) :=
          add_le_add hstep hbound
        _ = prefixOddSum n (N + 1) * Real.log (7 / 2) -
              ((N + 1 : ℕ) : ℝ) * Real.log 2 := by
          simp only [prefixOddSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
          ring

/-- The numerical inequality behind the exponent `11/20`. -/
lemma eleven_twentieth_log_neg :
    (11 / 20 : ℝ) * Real.log (7 / 2) - Real.log 2 < 0 := by
  have hpow : (7 / 2 : ℝ) ^ (11 : ℕ) < (2 : ℝ) ^ (20 : ℕ) := by
    norm_num [div_pow]
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (7 / 2 : ℝ) ^ (11 : ℕ)) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog ⊢
  linarith

/-- A prefix with no descent has odd-bit frequency strictly above `11/20`.
This is a finite statement and does not assert eventual Collatz descent. -/
lemma high_average_of_noEarlyDescent {n N : ℕ} (hn : 2 ≤ n) (hN : 0 < N)
    (hbad : NoEarlyDescent n N) : 11 / 20 < prefixOddSum n N / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogfac : 0 < Real.log (7 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hbound := log_orbit_sub_log_le_seven hn hbad
  have hnonneg : 0 ≤ Real.log (acceleratedOrbit n N : ℝ) - Real.log n := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hle : (n : ℝ) ≤ acceleratedOrbit n N := by exact_mod_cast hbad N le_rfl
    have hlog := Real.log_le_log hnR hle
    linarith
  by_contra h
  have havg : prefixOddSum n N / (N : ℝ) ≤ 11 / 20 := le_of_not_gt h
  have hcount : prefixOddSum n N ≤ (11 / 20 : ℝ) * N := by
    exact (div_le_iff₀ hNr).mp havg
  have hneg : prefixOddSum n N * Real.log (7 / 2) - (N : ℝ) * Real.log 2 < 0 := by
    calc
      prefixOddSum n N * Real.log (7 / 2) - (N : ℝ) * Real.log 2 ≤
          ((11 / 20 : ℝ) * N) * Real.log (7 / 2) - (N : ℝ) * Real.log 2 := by
        gcongr
      _ = (N : ℝ) * ((11 / 20 : ℝ) * Real.log (7 / 2) - Real.log 2) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hNr eleven_twentieth_log_neg
  linarith

end CollatzDeltaErgodic


namespace CollatzDeltaErgodic

/-- The word consisting of the first `N` coordinates of a binary sequence. -/
def wordPrefix (N : ℕ) (ω : SymbolSpace) : Fin N → Bool := fun i => ω i

/-- The real number of `true` bits in a finite binary word. -/
noncomputable def wordOddSum (N : ℕ) (w : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, bitValue (w i)

/-- The empirical frequency used in the strong law. -/
noncomputable def symbolicAverage (N : ℕ) (ω : SymbolSpace) : ℝ :=
  (∑ i ∈ Finset.range N, coordinateIndicator i ω) / N

/-- Words whose frequency of `true` bits is strictly above `11/20`. -/
noncomputable def highWords (N : ℕ) : Finset (Fin N → Bool) := by
  classical
  exact Finset.univ.filter (fun w => 11 / 20 < wordOddSum N w / (N : ℝ))

/-- The corresponding event on the Bernoulli sequence space. -/
def symbolicHigh (N : ℕ) : Set SymbolSpace :=
  {ω | 11 / 20 < symbolicAverage N ω}

lemma wordOddSum_parityPrefix (n N : ℕ) :
    wordOddSum N (parityPrefix N n) = prefixOddSum n N := by
  change (∑ i : Fin N, bitValue (oddBit (acceleratedStep^[i.val] n))) =
    ∑ k ∈ Finset.range N, bitValue (oddBit (acceleratedStep^[k] n))
  exact Fin.sum_univ_eq_sum_range
    (fun k => bitValue (oddBit (acceleratedStep^[k] n))) N

lemma symbolicAverage_eq_wordOddSum (N : ℕ) (ω : SymbolSpace) :
    symbolicAverage N ω = wordOddSum N (wordPrefix N ω) / (N : ℝ) := by
  unfold symbolicAverage wordOddSum wordPrefix coordinateIndicator
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => bitValue (ω i)) N).symm

@[simp] lemma mem_highWords {N : ℕ} {w : Fin N → Bool} :
    w ∈ highWords N ↔ 11 / 20 < wordOddSum N w / (N : ℝ) := by
  classical
  simp [highWords]

lemma symbolicHigh_eq_preimage (N : ℕ) :
    symbolicHigh N = wordPrefix N ⁻¹' (highWords N : Set (Fin N → Bool)) := by
  ext ω
  change (11 / 20 < symbolicAverage N ω) ↔ wordPrefix N ω ∈ highWords N
  rw [mem_highWords, ← symbolicAverage_eq_wordOddSum]

lemma preimage_wordPrefix_singleton {N : ℕ} (w : Fin N → Bool) :
    wordPrefix N ⁻¹' {w} = cylinder w := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, cylinder, Set.mem_setOf_eq]
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

lemma measureReal_cylinder {N : ℕ} (w : Fin N → Bool) :
    bernMeasure.real (cylinder w) = (1 / 2 : ℝ) ^ N := by
  simp [MeasureTheory.measureReal_def, ENNReal.toReal_pow]

/-- The high-average event is exactly the disjoint finite union of the
cylinders indexed by `highWords`. -/
lemma measureReal_symbolicHigh (N : ℕ) :
    bernMeasure.real (symbolicHigh N) =
      (highWords N).card * (1 / 2 : ℝ) ^ N := by
  classical
  calc
    bernMeasure.real (symbolicHigh N) =
        bernMeasure.real (wordPrefix N ⁻¹' (highWords N : Set (Fin N → Bool))) := by
      rw [symbolicHigh_eq_preimage]
    _ = ∑ w ∈ highWords N, bernMeasure.real (wordPrefix N ⁻¹' {w}) := by
      symm
      apply sum_measureReal_preimage_singleton
      intro w hw
      rw [preimage_wordPrefix_singleton]
      exact measurableSet_cylinder w
      intro a ha
      exact measure_ne_top _ _
    _ = (highWords N).card * (1 / 2 : ℝ) ^ N := by
      simp [preimage_wordPrefix_singleton, measureReal_cylinder]

lemma measurable_symbolicAverage (N : ℕ) : Measurable (symbolicAverage N) := by
  unfold symbolicAverage
  apply Measurable.div_const
  exact Finset.measurable_sum _ (fun i _ => measurable_coordinateIndicator i)

lemma measurableSet_symbolicHigh (N : ℕ) : MeasurableSet (symbolicHigh N) := by
  exact measurableSet_lt measurable_const (measurable_symbolicAverage N)

/-- The strong law, converted to convergence in measure on a probability space,
gives the required zero limit for the high-frequency event. -/
lemma tendsto_measureReal_symbolicHigh :
    Tendsto (fun N => bernMeasure.real (symbolicHigh N)) atTop (𝓝 0) := by
  have hcm : TendstoInMeasure bernMeasure symbolicAverage atTop (fun _ => (1 / 2 : ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun N => (measurable_symbolicAverage N).aestronglyMeasurable)
    simpa only [symbolicAverage] using ae_tendsto_coordinate_average
  have hdist := (tendstoInMeasure_iff_measureReal_dist.mp hcm)
    (1 / 20 : ℝ) (by norm_num)
  change Tendsto (fun N => bernMeasure.real
    {ω | (1 / 20 : ℝ) ≤ dist (symbolicAverage N ω) (1 / 2)}) atTop (𝓝 0) at hdist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist
    (fun N => measureReal_nonneg) (fun N => measureReal_mono ?_)
  intro ω hω
  change 11 / 20 < symbolicAverage N ω at hω
  change (1 / 20 : ℝ) ≤ dist (symbolicAverage N ω) (1 / 2)
  rw [Real.dist_eq, abs_of_pos (by linarith : 0 < symbolicAverage N ω - 1 / 2)]
  linarith

end CollatzDeltaErgodic


namespace CollatzDeltaErgodic

/-- Starting points in `[2, 2^N)` having no strict descent through time `N`. -/
def badResidues (N : ℕ) : Finset ℕ :=
  (Finset.Ico 2 (2 ^ N)).filter (fun n => ∀ k ≤ N, n ≤ acceleratedOrbit n k)

/-- Their proportion among all `2^N` residues; this is only a convenient
intermediate normalization. -/
noncomputable def badRatio (N : ℕ) : ℝ :=
  (badResidues N).card / ((2 ^ N : ℕ) : ℝ)

/-- Their actual proportion among the integers in `[2, 2^N)`. -/
noncomputable def badFraction (N : ℕ) : ℝ :=
  (badResidues N).card / ((Finset.Ico 2 (2 ^ N)).card : ℝ)

lemma card_range_filter_highWords (N : ℕ) :
    ((Finset.range (2 ^ N)).filter
      (fun n => parityPrefix N n ∈ highWords N)).card = (highWords N).card := by
  classical
  calc
    ((Finset.range (2 ^ N)).filter
        (fun n => parityPrefix N n ∈ highWords N)).card =
        ∑ w ∈ highWords N, ((Finset.range (2 ^ N)).filter
          (fun n => parityPrefix N n = w)).card :=
      (Finset.sum_card_fiberwise_eq_card_filter
        (Finset.range (2 ^ N)) (highWords N) (parityPrefix N)).symm
    _ = ∑ _w ∈ highWords N, 1 := by
      apply Finset.sum_congr rfl
      intro w hw
      exact card_range_parityPrefix_eq N w
    _ = (highWords N).card := by simp

lemma badResidues_subset_high {N : ℕ} (hN : 0 < N) :
    badResidues N ⊆ (Finset.range (2 ^ N)).filter
      (fun n => parityPrefix N n ∈ highWords N) := by
  classical
  intro n hn
  simp only [badResidues, Finset.mem_filter, Finset.mem_Ico] at hn
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨hn.1.2, ?_⟩
  rw [mem_highWords, wordOddSum_parityPrefix]
  exact high_average_of_noEarlyDescent hn.1.1 hN hn.2

lemma card_badResidues_le_highWords {N : ℕ} (hN : 0 < N) :
    (badResidues N).card ≤ (highWords N).card := by
  rw [← card_range_filter_highWords N]
  exact Finset.card_le_card (badResidues_subset_high hN)

lemma badRatio_le_measureReal_symbolicHigh {N : ℕ} (hN : 0 < N) :
    badRatio N ≤ bernMeasure.real (symbolicHigh N) := by
  rw [measureReal_symbolicHigh]
  unfold badRatio
  have hc : ((badResidues N).card : ℝ) ≤ (highWords N).card := by
    exact_mod_cast card_badResidues_le_highWords hN
  calc
    ((badResidues N).card : ℝ) / ((2 ^ N : ℕ) : ℝ) ≤
        (highWords N).card / ((2 ^ N : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = (highWords N).card * (1 / 2 : ℝ) ^ N := by
      simp [div_pow, div_eq_mul_inv]

lemma tendsto_badRatio : Tendsto badRatio atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_measureReal_symbolicHigh ?_ ?_
  · exact Eventually.of_forall (fun N => by unfold badRatio; positivity)
  · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    exact badRatio_le_measureReal_symbolicHigh hN

lemma badFraction_le_two_badRatio {N : ℕ} (hN : 2 ≤ N) :
    badFraction N ≤ 2 * badRatio N := by
  have hp4 : 4 ≤ 2 ^ N := by
    have h := Nat.pow_le_pow_right (n := 2) (by norm_num) hN
    norm_num at h
    exact h
  have hp2 : 2 ≤ 2 ^ N := by omega
  have hden : 0 < 2 ^ N - 2 := by omega
  have hpR : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
  have hdenR : (0 : ℝ) < (((2 ^ N - 2 : ℕ)) : ℝ) := by exact_mod_cast hden
  have hhalf : ((2 ^ N : ℕ) : ℝ) / 2 ≤ (((2 ^ N - 2 : ℕ)) : ℝ) := by
    rw [Nat.cast_sub hp2]
    have hp4R : (4 : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast hp4
    norm_num only [Nat.cast_ofNat]
    linarith
  unfold badFraction badRatio
  rw [Nat.card_Ico]
  calc
    ((badResidues N).card : ℝ) / (((2 ^ N - 2 : ℕ)) : ℝ) ≤
        ((badResidues N).card : ℝ) / (((2 ^ N : ℕ) : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    _ = 2 * (((badResidues N).card : ℝ) / ((2 ^ N : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hpR]
      <;> ring

lemma tendsto_badFraction : Tendsto badFraction atTop (𝓝 0) := by
  have htwo : Tendsto (fun N => 2 * badRatio N) atTop (𝓝 0) := by
    simpa using tendsto_badRatio.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo ?_ ?_
  · exact Eventually.of_forall (fun N => by unfold badFraction; positivity)
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    exact badFraction_le_two_badRatio hN

/-- **Terras density theorem, finite-prefix form.**  The real proportion of
starting points `2 ≤ n < 2^N` for which no iterate up to time `N` is strictly
below `n` tends to zero.  This is a density statement only: it neither asserts
nor assumes pointwise Collatz descent. -/
theorem terras_density :
    Tendsto (fun N : ℕ =>
      (((Finset.Ico 2 (2 ^ N)).filter (fun n =>
        ∀ k ≤ N, n ≤ acceleratedOrbit n k)).card : ℝ) /
      ((Finset.Ico 2 (2 ^ N)).card : ℝ)) atTop (𝓝 0) := by
  exact tendsto_badFraction

end CollatzDeltaErgodic

#print axioms CollatzDeltaErgodic.terras_density
#print axioms CollatzDeltaErgodic.high_average_of_noEarlyDescent
#print axioms CollatzDeltaErgodic.tendsto_measureReal_symbolicHigh
#print axioms CollatzDeltaErgodic.measureReal_symbolicHigh
#print axioms CollatzDeltaErgodic.tendsto_badFraction
