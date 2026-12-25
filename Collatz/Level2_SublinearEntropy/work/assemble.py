#!/usr/bin/env python3
"""Assemble the checked Level 2 components into one autonomous Lean module."""
from pathlib import Path
import re

LEVEL = Path(__file__).resolve().parents[1]
ROOT = LEVEL.parents[1]
COMP = LEVEL / "work" / "components"
OUT = LEVEL / "CollatzSublinearEntropy.lean"


def body(name: str, namespace: str) -> str:
    text = (COMP / name).read_text()
    text = text.replace("import Mathlib\n", "")
    text = text.split(f"\nend {namespace}\n", 1)[0].strip()
    text = text.replace(f"namespace {namespace}\n", "")
    return "\n".join(line for line in text.splitlines()
                     if not line.startswith("#print axioms"))


entropy = body("EntropyTails.lean", "CollatzSublinearEntropy")
counting = body("DyadicCounting.lean", "CollatzSublinearEntropy")
# Remove the obsolete module-level threshold comment, retaining the first declaration.
marker = "/-- The Terras--Lagarias accelerated map:"
assert marker in counting
counting = marker + counting.split(marker, 1)[1]

korec = body("KorecChernoff.lean", "CollatzSublinearEntropy")
korec = korec.replace("oddCount", "oddCountRecursive")
korec = re.sub(r"\bT\b", "acceleratedStep", korec)
# Use the dyadic-block definitions already supplied by the counting component.
korec = korec.replace("/-- The accelerated Collatz map. -/\ndef acceleratedStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2\n\n", "")
# Keep the alternative bad-fraction modal wrappers, with names distinct from
# the requested good-predicate operators defined below.
korec = korec.replace("BoxQuantDyadic", "BoxQuantBadDyadic")
korec = korec.replace("BoxAsDyadic", "BoxAsBadDyadic")
korec = korec.replace("boxQuantDyadic", "boxQuantBadDyadic")
korec = korec.replace("boxAsDyadic", "boxAsBadDyadic")
# Drop the adapted source header: its historical threshold discussion is
# superseded by the verified documentation in the assembled module.
marker = "/-- Number of odd values among"
assert marker in korec
korec = marker + korec.split(marker, 1)[1]

header = r'''import Mathlib

/-!
# Sublinear Korec contraction, binary entropy and dyadic modal operators

This autonomous module works in `CollatzSublinearEntropy` and imports only
Mathlib.  It proves the binomial entropy bounds, exact dyadic parity counts,
the requested sublinear logarithmic estimate, exponential Korec decay with an
explicit entropy gap, and the asymptotic dyadic box semantics.  No global
Collatz assertion and no custom foundational assumption is made.

The finite-residue and Chernoff arguments are adapted from
`azadveersingh/korec-lean`, commit
`b3ebb745f4d2380c095a05e54d73d9b38e415c64`, licensed Apache-2.0.
The entropy tails, sublinear estimate, explicit entropy-gap packaging and the
requested modal interface are assembled and newly verified in this module.

For `θ > thetaKorec`, the failed-descent estimate forces a *high* odd-step
frequency: `β(θ) = θ log 2 / log 3 > 1/2`.  The rare upper binomial tail is
therefore taken at `c` strictly between `1/2` and `β(θ)`.  The auxiliary
`(1-θ) log 2 / log 3` cutoff is not used as a substitute for this threshold.
-/

namespace CollatzSublinearEntropy

attribute [local instance] Classical.propDecidable
'''

basics = r'''
/-- Binary Shannon entropy in natural-logarithm units, with zero values outside
of the open unit interval exactly as requested by the specification. -/
noncomputable def binaryShannonEntropy (p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then -p * Real.log p - (1 - p) * Real.log (1 - p) else 0

/-- On the closed unit interval the requested definition is Mathlib's entropy. -/
lemma binaryShannonEntropy_eq_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryShannonEntropy p = Real.binEntropy p := by
  by_cases hp0' : p = 0
  · subst p
    simp [binaryShannonEntropy]
  by_cases hp1' : p = 1
  · subst p
    simp [binaryShannonEntropy]
  have hp : 0 < p ∧ p < 1 := ⟨lt_of_le_of_ne hp0 (Ne.symm hp0'),
    lt_of_le_of_ne hp1 hp1'⟩
  rw [binaryShannonEntropy, if_pos hp, Real.binEntropy]
  simp only [Real.log_inv]
  ring

lemma binaryShannonEntropy_nonneg (p : ℝ) : 0 ≤ binaryShannonEntropy p := by
  by_cases hp : 0 < p ∧ p < 1
  · rw [binaryShannonEntropy_eq_binEntropy hp.1.le hp.2.le]
    exact Real.binEntropy_nonneg hp.1.le hp.2.le
  · rw [binaryShannonEntropy, if_neg hp]

lemma binaryShannonEntropy_le_logTwo (p : ℝ) :
    binaryShannonEntropy p ≤ Real.log 2 := by
  by_cases hp : 0 < p ∧ p < 1
  · rw [binaryShannonEntropy_eq_binEntropy hp.1.le hp.2.le]
    exact Real.binEntropy_le_log_two
  · rw [binaryShannonEntropy, if_neg hp]
    exact (Real.log_pos (by norm_num)).le

@[simp] lemma binaryShannonEntropy_half :
    binaryShannonEntropy (1 / 2) = Real.log 2 := by
  rw [binaryShannonEntropy_eq_binEntropy (by norm_num) (by norm_num)]
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]

/-- The binomial coefficient estimate using the requested entropy definition. -/
lemma choose_le_exp_mul_binaryShannonEntropy {k j : ℕ} (hjk : j ≤ k) :
    (Nat.choose k j : ℝ) ≤
      Real.exp ((k : ℝ) * binaryShannonEntropy ((j : ℝ) / (k : ℝ))) := by
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hp0 : 0 ≤ (j : ℝ) / (k : ℝ) := by positivity
  have hp1 : (j : ℝ) / (k : ℝ) ≤ 1 := by
    by_cases hk : k = 0
    · subst k
      simp
    · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      rw [div_le_one₀ hkpos]
      exact_mod_cast hjk
  rw [binaryShannonEntropy_eq_binEntropy hp0 hp1]
  exact choose_le_exp_mul_binEntropy hjk

/-- The requested upper-tail bound in unnormalized form. -/
lemma sum_upperTail_le_binaryShannonEntropy {c : ℝ}
    (hc : (2 : ℝ)⁻¹ < c) (hc1 : c < 1) (k : ℕ) :
    (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) ≤
      ((k : ℝ) + 1) * Real.exp ((k : ℝ) * binaryShannonEntropy c) := by
  rw [binaryShannonEntropy_eq_binEntropy (by linarith) (by linarith)]
  exact sum_upperTail_le hc.le hc1.le k

/-- The entropy gap attached to the requested entropy definition. -/
noncomputable def binaryEntropyGap (c : ℝ) : ℝ :=
  Real.log 2 - binaryShannonEntropy c

lemma binaryEntropyGap_pos {c : ℝ} (hc : c ≠ (2 : ℝ)⁻¹) :
    0 < binaryEntropyGap c := by
  by_cases hc0 : 0 ≤ c
  · by_cases hc1 : c ≤ 1
    · rw [binaryEntropyGap, binaryShannonEntropy_eq_binEntropy hc0 hc1]
      exact entropyGap_pos_of_ne_half hc
    · have hnot : ¬ (0 < c ∧ c < 1) := by push Not; intro h; linarith
      rw [binaryEntropyGap, binaryShannonEntropy, if_neg hnot]
      simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  · have hnot : ¬ (0 < c ∧ c < 1) := by push Not; intro h; linarith
    rw [binaryEntropyGap, binaryShannonEntropy, if_neg hnot]
    simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- The accelerated orbit, with time zero equal to its starting point. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] lemma acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

lemma acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n
'''

sublinear = r'''
/-- The real-valued odd indicator. -/
noncomputable def oddReal (n : ℕ) : ℝ := if n % 2 = 1 then 1 else 0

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

lemma log_acceleratedStep_even {n : ℕ} (hn : 1 ≤ n) (h : n % 2 = 0) :
    Real.log (acceleratedStep n : ℝ) - Real.log n = -Real.log 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [acceleratedStep_cast_even h, Real.log_div hn0 (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- One-step logarithmic estimate with a lower `rpow` bound on the input. -/
lemma log_acceleratedStep_sub_log_le_sublinear {θ : ℝ} {n x : ℕ} (hn : 2 ≤ n) (hx : 1 ≤ x)
    (hxbound : (n : ℝ) ^ θ ≤ (x : ℝ)) :
    Real.log (acceleratedStep x : ℝ) - Real.log x ≤
      oddReal x * Real.log 3 - Real.log 2 +
        oddReal x * Real.log (1 + 1 / (3 * (n : ℝ) ^ θ)) := by
  by_cases h : x % 2 = 0
  · have hodd : ¬ x % 2 = 1 := by omega
    rw [log_acceleratedStep_even hx h]
    simp [oddReal, hodd]
  · have hodd : x % 2 = 1 := by omega
    have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hfactorPos : (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)) := by positivity
    have hfactor : (3 * (x : ℝ) + 1) / 2 =
        ((x : ℝ) * (3 / 2)) * (1 + 1 / (3 * (x : ℝ))) := by
      field_simp
    rw [acceleratedStep_cast_odd hodd, hfactor]
    rw [Real.log_mul (mul_ne_zero (ne_of_gt hxR) (by norm_num))
      (ne_of_gt hfactorPos)]
    rw [Real.log_mul (ne_of_gt hxR) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    have hθpos : (0 : ℝ) < (n : ℝ) ^ θ :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
    have hle : 1 + 1 / (3 * (x : ℝ)) ≤ 1 + 1 / (3 * (n : ℝ) ^ θ) := by
      gcongr
    have hlog := Real.log_le_log hfactorPos hle
    simp [oddReal, hodd]
    ring_nf at hlog ⊢
    linarith

/-- The requested sublinear logarithmic trajectory estimate. -/
theorem log_acceleratedOrbit_sub_log_le_sublinear {θ : ℝ} (hθ1 : θ ≤ 1)
    {n k : ℕ} (hn : 2 ≤ n)
    (hbad : ∀ m ∈ Finset.Icc 1 k, (n : ℝ) ^ θ ≤ (acceleratedOrbit n m : ℝ)) :
    Real.log (acceleratedOrbit n k : ℝ) - Real.log n ≤
      (oddCountRecursive n k : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 +
        (oddCountRecursive n k : ℝ) * Real.log (1 + 1 / (3 * (n : ℝ) ^ θ)) := by
  induction k with
  | zero => simp [oddCountRecursive]
  | succ k ih =>
      have hbadK : ∀ m ∈ Finset.Icc 1 k,
          (n : ℝ) ^ θ ≤ (acceleratedOrbit n m : ℝ) := by
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        exact hbad m (Finset.mem_Icc.mpr
          ⟨hm'.1, hm'.2.trans (Nat.le_succ k)⟩)
      have hxbound : (n : ℝ) ^ θ ≤ (acceleratedOrbit n k : ℝ) := by
        by_cases hk : k = 0
        · subst k
          simp only [acceleratedOrbit_zero]
          exact Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ n by omega)) hθ1
        · have hk1 : 1 ≤ k := by omega
          exact hbad k (Finset.mem_Icc.mpr ⟨hk1, Nat.le_succ k⟩)
      have hx : 1 ≤ acceleratedOrbit n k := by
        have hpos : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
        have hle : 0 < (acceleratedOrbit n k : ℝ) := hpos.trans_le hxbound
        exact_mod_cast (show 0 < acceleratedOrbit n k by exact_mod_cast hle)
      have hstep := log_acceleratedStep_sub_log_le_sublinear (θ := θ) hn hx hxbound
      have hbound := ih hbadK
      have hoddcast : oddReal (acceleratedOrbit n k) =
          ((acceleratedStep^[k] n % 2 : ℕ) : ℝ) := by
        by_cases h : (acceleratedStep^[k] n) % 2 = 1
        · simp [oddReal, acceleratedOrbit, h]
        · have h0 : (acceleratedStep^[k] n) % 2 = 0 := by omega
          simp [oddReal, acceleratedOrbit, h0]
      rw [hoddcast] at hstep
      rw [acceleratedOrbit_succ]
      simp only [oddCountRecursive, Nat.cast_add]
      ring_nf at hstep hbound ⊢
      linarith
'''

# The actual sublinear proof and top-level assembly are appended separately below.
extra = r'''
/-- The recursive odd count used by the orbit estimates agrees with the Boolean
sum used by the parity-prefix counting component. -/
lemma oddCountRecursive_eq_oddCount (n k : ℕ) :
    oddCountRecursive n k = oddCount n k := by
  induction k with
  | zero => simp [oddCountRecursive, oddCount]
  | succ k ih =>
      rw [oddCountRecursive, oddCount_succ, ih]
      rcases Nat.mod_two_eq_zero_or_one (acceleratedStep^[k] n) with h | h <;>
        simp [oddBit, h]

/-- `1 - beta(theta)` is positive in the exponent range considered by Korec. -/
lemma beta_lt_one {θ : ℝ} (hθ1 : θ < 1) : beta θ < 1 := by
  have hlog : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hpos : 0 < Real.log 2 := log_two_pos
  rw [beta, div_lt_one log_three_pos]
  nlinarith [mul_lt_mul_of_pos_right hθ1 hpos]

/-- Entropic threshold halfway between `1/2` and the failed-descent threshold. -/
noncomputable def korecEntropyC (θ : ℝ) : ℝ := (1 / 2 + beta θ) / 2

/-- Positive entropy gap at `korecEntropyC`. -/
noncomputable def korecEntropyGap (θ : ℝ) : ℝ :=
  entropyGap (korecEntropyC θ)

/-- Explicit scale after which the additive `+1` in the finite orbit estimate is
absorbed by the gap between `korecEntropyC` and `beta`. -/
noncomputable def korecEntropyK0 (θ : ℝ) (_hθ : thetaKorec < θ) : ℕ :=
  Nat.ceil ((beta θ - korecEntropyC θ)⁻¹)

lemma half_lt_korecEntropyC {θ : ℝ} (hθ : thetaKorec < θ) :
    (2 : ℝ)⁻¹ < korecEntropyC θ := by
  have h := beta_gt_half hθ
  unfold korecEntropyC
  linarith

lemma korecEntropyC_lt_beta {θ : ℝ} (hθ : thetaKorec < θ) :
    korecEntropyC θ < beta θ := by
  have h := beta_gt_half hθ
  unfold korecEntropyC
  linarith

lemma korecEntropyC_lt_one {θ : ℝ} (hθ1 : θ < 1) : korecEntropyC θ < 1 := by
  have h := beta_lt_one hθ1
  have h0 : (2 : ℝ)⁻¹ < 1 := by norm_num
  unfold korecEntropyC
  linarith

lemma korecEntropyGap_pos (θ : ℝ) (hθ : thetaKorec < θ) :
    0 < korecEntropyGap θ := by
  apply entropyGap_pos_of_ne_half
  exact ne_of_gt (half_lt_korecEntropyC hθ)

lemma korecEntropyK0_pos (θ : ℝ) (hθ : thetaKorec < θ) :
    0 < korecEntropyK0 θ hθ := by
  apply Nat.ceil_pos.mpr
  exact inv_pos.mpr (sub_pos.mpr (korecEntropyC_lt_beta hθ))

lemma one_div_le_beta_sub_korecEntropyC (θ : ℝ) (hθ : thetaKorec < θ)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    1 / (k : ℝ) ≤ beta θ - korecEntropyC θ := by
  have hkpos : 0 < k := (korecEntropyK0_pos θ hθ).trans_le hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hbase : (beta θ - korecEntropyC θ)⁻¹ ≤ (k : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hpos : 0 < beta θ - korecEntropyC θ := sub_pos.mpr (korecEntropyC_lt_beta hθ)
  have hmul := mul_le_mul_of_nonneg_left hbase hpos.le
  rw [mul_inv_cancel₀ (ne_of_gt hpos)] at hmul
  exact (div_le_iff₀ hkR).2 (by nlinarith)

/-- A bad residue has odd count strictly above the entropic threshold. -/
lemma korecEntropyC_mul_lt_oddCountRecursive {θ : ℝ} (hθ : thetaKorec < θ)
    {k r : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) (hr : r ∈ badRes θ k) :
    korecEntropyC θ * (k : ℝ) < (oddCountRecursive r k : ℝ) := by
  have hkpos : 0 < k := (korecEntropyK0_pos θ hθ).trans_le hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hrcond := (Finset.mem_filter.mp hr).2
  have hlog := Real.log_lt_log (by positivity) hrcond
  rw [Real.log_rpow (by norm_num), Real.log_pow] at hlog
  have hbeta : beta θ * (k : ℝ) < (oddCountRecursive r k : ℝ) + 1 := by
    rw [beta, div_mul_eq_mul_div, div_lt_iff₀ log_three_pos]
    push_cast at hlog ⊢
    nlinarith
  have hsmall := one_div_le_beta_sub_korecEntropyC θ hθ hk
  have hmul := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg k)
  have hdiff : 1 ≤ (beta θ - korecEntropyC θ) * (k : ℝ) := by
    have hone : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp
    nlinarith
  nlinarith

/-- The bad block is dominated by the exact upper odd-count tail. -/
lemma card_badBlock_le_realUpperOddTail (θ : ℝ) (hθ : thetaKorec < θ)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    (badBlock θ k).card ≤ (realUpperOddTail k (korecEntropyC θ)).card := by
  classical
  have hkpos : 0 < k := (korecEntropyK0_pos θ hθ).trans_le hk
  have hk1 : 1 ≤ k := hkpos
  have hsub : (badRes θ k).image (fun r => 2 ^ k + r) ⊆
      realUpperOddTail k (korecEntropyC θ) := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    have hrcond := korecEntropyC_mul_lt_oddCountRecursive hθ hk hr
    rw [realUpperOddTail, Finset.mem_filter]
    constructor
    · rw [dyadicBlock_eq_image]
      exact Finset.mem_image.mpr ⟨r, (Finset.mem_filter.mp hr).1, rfl⟩
    · rw [oddCount_add_two_pow, ← oddCountRecursive_eq_oddCount]
      exact hrcond.le
  calc
    (badBlock θ k).card ≤ ((badRes θ k).image (fun r => 2 ^ k + r)).card :=
      Finset.card_le_card (badBlock_subset_image (theta_pos_of_korec_lt hθ).le hk1)
    _ ≤ (realUpperOddTail k (korecEntropyC θ)).card := Finset.card_le_card hsub

/-- Convert the exact ceiling-indexed tail to the entropy component's real tail. -/
lemma sum_realUpperOddTail_eq_upperTail (k : ℕ) (c : ℝ) :
    (∑ l ∈ Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1),
      (Nat.choose k l : ℝ)) = ∑ j ∈ upperTail k c, (Nat.choose k j : ℝ) := by
  have hset : Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1) = upperTail k c := by
    ext j
    simp [upperTail, Nat.ceil_le, and_comm]
  rw [hset]

/-- **Exponential Korec estimate with the explicit entropy gap.** -/
theorem badBlockFraction_le_entropyGap_exp (θ : ℝ) (hθ : thetaKorec < θ)
    (hθ1 : θ < 1) {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    badBlockFraction θ k ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecEntropyGap θ * (k : ℝ)) := by
  have hcard := card_badBlock_le_realUpperOddTail θ hθ hk
  have hfrac : badBlockFraction θ k ≤
      ((realUpperOddTail k (korecEntropyC θ)).card : ℝ) / (2 : ℝ) ^ k := by
    unfold badBlockFraction
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  calc
    badBlockFraction θ k ≤
        ((realUpperOddTail k (korecEntropyC θ)).card : ℝ) / (2 : ℝ) ^ k := hfrac
    _ = (∑ j ∈ upperTail k (korecEntropyC θ), (Nat.choose k j : ℝ)) /
        (2 : ℝ) ^ k := by
      rw [card_realUpperOddTail]
      push_cast
      rw [sum_realUpperOddTail_eq_upperTail]
    _ ≤ ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * entropyGap (korecEntropyC θ)) :=
      normalized_upperTail_le (half_lt_korecEntropyC hθ).le
        (korecEntropyC_lt_one hθ1).le k
    _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-korecEntropyGap θ * (k : ℝ)) := by
      simp only [korecEntropyGap, Nat.cast_add, Nat.cast_one]
      congr 2
      ring

/-- The gap used by the entropy-tail proof agrees with the requested
`binaryShannonEntropy` gap on the relevant interval. -/
lemma korecEntropyGap_eq_binaryEntropyGap {θ : ℝ}
    (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    korecEntropyGap θ = binaryEntropyGap (korecEntropyC θ) := by
  unfold korecEntropyGap binaryEntropyGap entropyGap
  rw [binaryShannonEntropy_eq_binEntropy
    (by have := half_lt_korecEntropyC hθ; positivity)
    (korecEntropyC_lt_one hθ1).le]

/-- The same estimate with the literal `binaryShannonEntropy` gap. -/
theorem badBlockFraction_le_requestedEntropyGap_exp
    (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    badBlockFraction θ k ≤ ((k + 1 : ℕ) : ℝ) *
      Real.exp (-binaryEntropyGap (korecEntropyC θ) * (k : ℝ)) := by
  rw [← korecEntropyGap_eq_binaryEntropyGap hθ hθ1]
  exact badBlockFraction_le_entropyGap_exp θ hθ hθ1 hk

/-- Literal dyadic-box denominator with the requested entropy gap. -/
theorem korec_dyadic_entropy_exp (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    ((badBlock θ k).card : ℝ) /
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) *
        Real.exp (-binaryEntropyGap (korecEntropyC θ) * (k : ℝ)) := by
  rw [card_dyadicBox, Nat.cast_pow]
  norm_num
  simpa only [badBlockFraction, Nat.cast_add, Nat.cast_one, neg_mul] using
    badBlockFraction_le_requestedEntropyGap_exp θ hθ hθ1 hk

/-- The brief's existential `k₀`, `δ` package, with `δ` an actual entropy gap. -/
theorem exists_korecEntropyDecay (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    ∃ k₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ k ≥ k₀,
      badBlockFraction θ k ≤
        ((k + 1 : ℕ) : ℝ) * Real.exp (-δ * (k : ℝ)) := by
  refine ⟨korecEntropyK0 θ hθ, binaryEntropyGap (korecEntropyC θ), ?_, ?_⟩
  · rw [← korecEntropyGap_eq_binaryEntropyGap hθ hθ1]
    exact korecEntropyGap_pos θ hθ
  · exact fun k hk => badBlockFraction_le_requestedEntropyGap_exp θ hθ hθ1 hk

/-- Quantitative dyadic box: at least proportion `p` of the block satisfies `P`. -/
def BoxQuantDyadic (k : ℕ) (p : ℝ) (P : ℕ → Prop) : Prop := by
  classical
  exact p ≤ ((dyadicBlock k).filter P).card / (2 ^ k : ℝ)

/-- Asymptotic dyadic necessity for a fixed predicate, exactly as requested. -/
def BoxAsDyadic (P : ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p P

/-- Family version needed for predicates whose time interval depends on `k`. -/
def BoxAsDyadicFamily (P : ℕ → ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p (P k)

lemma goodBlock_eq_filter (θ : ℝ) (k : ℕ) :
    goodBlock θ k = (dyadicBlock k).filter
      (fun n => ∃ m ∈ Finset.Icc 1 k, (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  classical
  ext n
  simp only [dyadicBlock, Finset.mem_filter, mem_goodBlock_iff]

/-- Direct modal corollary of density one for the finite-horizon good blocks. -/
theorem exists_boxQuantDyadic_korec (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1)
    {p : ℝ} (hp : p < 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p
      (fun n => ∃ m ∈ Finset.Icc 1 k, (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  have hev : ∀ᶠ k : ℕ in atTop, p < goodBlockFraction θ k :=
    (tendsto_goodBlockFraction θ hθ hθ1).eventually (Ioi_mem_nhds hp)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨k₀, fun k hk => ?_⟩
  have h := hk₀ k hk
  rw [BoxQuantDyadic, ← goodBlock_eq_filter]
  exact h.le

/-- Asymptotic necessity for the literal finite-horizon family. -/
theorem boxAsDyadicFamily_korec (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    BoxAsDyadicFamily (fun k n =>
      ∃ m ∈ Finset.Icc 1 k, (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  intro p hp
  exact exists_boxQuantDyadic_korec θ hθ hθ1 hp

/-- Asymptotic necessity for the fixed positive-time sublinear descent predicate.
Both restrictions are essential: `θ < 1` excludes the trivial superlinear regime,
and `0 < m` prevents the time-zero witness from trivializing the conclusion. -/
theorem boxAsDyadic_korec (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    BoxAsDyadic (fun n => ∃ m : ℕ, 0 < m ∧
      (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  intro p hp
  obtain ⟨k₀, hk₀⟩ := exists_boxQuantDyadic_korec θ hθ hθ1 hp
  refine ⟨k₀, fun k hk => ?_⟩
  have h := hk₀ k hk
  rw [BoxQuantDyadic] at h ⊢
  apply h.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card (by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨m, hm, hdesc⟩ := hn.2
    exact ⟨m, (Finset.mem_Icc.mp hm).1, hdesc⟩))
'''

text = "\n\n".join([header, entropy, counting, basics, korec, sublinear, extra, "end CollatzSublinearEntropy\n"])
OUT.write_text(text)

names = []
for match in re.finditer(r"^(?:@\[simp\]\s*)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)", text, re.M):
    name = match.group(1)
    if name not in names:
        names.append(name)
for name in ["tilt", "korecDelta", "korecK0", "korecEntropyK0"]:
    if name not in names:
        names.append(name)
with OUT.open("a") as f:
    f.write("\n-- Mechanical dependency audit of every public named theorem/lemma.\n")
    for name in names:
        f.write(f"#print axioms CollatzSublinearEntropy.{name}\n")
print(f"Wrote {OUT.relative_to(ROOT)} with {len(names)} axiom checks")
