import Mathlib

/-!
# Level 3: dyadic boxes and pointwise modal transfer

This file is autonomous.  It records the exact dyadic-box conventions of Level 2
and proves the transfer principles which are valid for an arbitrary predicate.
In particular, asymptotic dyadic density one does **not** imply pointwise truth.
The inverse implication is available only through an explicitly named transfer
hypothesis.

No statement in this file asserts the Collatz conjecture or excludes a
nontrivial Collatz cycle.
-/

set_option autoImplicit false

namespace CollatzLevel3Modal

/-- The Terras--Lagarias accelerated map: an odd step is immediately halved. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The dyadic block `[2^k, 2^(k+1))`, exactly as in Level 2. -/
def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- At least proportion `p` of the length-`k` dyadic block satisfies `P`. -/
def BoxQuantDyadic (k : ℕ) (p : ℝ) (P : ℕ → Prop) : Prop := by
  classical
  exact p ≤ ((dyadicBlock k).filter P).card / (2 ^ k : ℝ)

/-- Asymptotic dyadic density one of a fixed predicate. -/
def BoxAsDyadic (P : ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p P

/-- Family version for predicates whose finite horizon depends on the box scale. -/
def BoxAsDyadicFamily (P : ℕ → ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p (P k)

/-- Pointwise truth on all positive integers. -/
def BoxPointwise (P : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 1 ≤ n → P n

/-- Every positive accelerated orbit is bounded.  This is the literal
no-divergence hypothesis; it is not a density statement. -/
def NoDivergentOrbitHypothesis : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ k : ℕ, acceleratedStep^[k] n ≤ B

/-- An explicitly labelled inverse-transfer interface for one predicate. -/
def BoxPointwiseTransferHypothesis (P : ℕ → Prop) : Prop :=
  BoxAsDyadic P → BoxPointwise P

/-- A quantitative sufficient condition for inverse transfer: any pointwise
failure forces a uniform positive asymptotic density of failures in dyadic
boxes.  Unlike `BoxPointwiseTransferHypothesis`, this condition talks only about
bad-point counts, not about the desired pointwise conclusion. -/
def DyadicFailureDensityHypothesis (P : ℕ → Prop) : Prop := by
  classical
  exact ∀ n : ℕ, 1 ≤ n → ¬ P n →
    ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      δ ≤ ((dyadicBlock k).filter (fun m => ¬ P m)).card / (2 ^ k : ℝ)

/-- The dyadic block is the translate of `range (2^k)` by `2^k`. -/
lemma dyadicBlock_eq_image (k : ℕ) :
    dyadicBlock k = (Finset.range (2 ^ k)).image (fun r => 2 ^ k + r) := by
  ext n
  simp only [dyadicBlock, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨n - 2 ^ k, by omega, by omega⟩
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

/-- If a predicate holds throughout a dyadic block, its proportion is one. -/
lemma boxQuantDyadic_of_forall {k : ℕ} {p : ℝ} {P : ℕ → Prop}
    (hp : p ≤ 1) (hP : ∀ n ∈ dyadicBlock k, P n) :
    BoxQuantDyadic k p P := by
  classical
  rw [BoxQuantDyadic, Finset.filter_eq_self.mpr hP, card_dyadicBlock]
  simpa [Nat.cast_pow] using hp

/-- Pointwise truth gives quantitative density one in every dyadic block. -/
theorem boxQuantDyadic_of_boxPointwise {P : ℕ → Prop}
    (hP : BoxPointwise P) {k : ℕ} {p : ℝ} (hp : p ≤ 1) :
    BoxQuantDyadic k p P := by
  apply boxQuantDyadic_of_forall hp
  intro n hn
  exact hP n (one_le_of_mem_dyadicBlock hn)

/-- The valid, immediate direction of modal transfer. -/
theorem boxAsDyadic_of_boxPointwise {P : ℕ → Prop}
    (hP : BoxPointwise P) : BoxAsDyadic P := by
  intro p hp
  exact ⟨0, fun k _ => boxQuantDyadic_of_boxPointwise hP hp.le⟩

/-- Quantitative box bounds are monotone in the predicate. -/
theorem boxQuantDyadic_mono {k : ℕ} {p : ℝ} {P Q : ℕ → Prop}
    (h : BoxQuantDyadic k p P) (hPQ : ∀ n, P n → Q n) :
    BoxQuantDyadic k p Q := by
  classical
  rw [BoxQuantDyadic] at h ⊢
  have hsub : (dyadicBlock k).filter P ⊆ (dyadicBlock k).filter Q := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hPQ n hn.2⟩
  apply h.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card hsub

/-- Asymptotic dyadic density one is monotone in the predicate. -/
theorem boxAsDyadic_mono {P Q : ℕ → Prop}
    (h : BoxAsDyadic P) (hPQ : ∀ n, P n → Q n) : BoxAsDyadic Q := by
  intro p hp
  obtain ⟨k₀, hk₀⟩ := h p hp
  exact ⟨k₀, fun k hk => boxQuantDyadic_mono (hk₀ k hk) hPQ⟩

/-- A family bound implies the same bound for any common consequence. -/
theorem boxAsDyadic_of_family {P : ℕ → ℕ → Prop} {Q : ℕ → Prop}
    (h : BoxAsDyadicFamily P) (hPQ : ∀ k n, P k n → Q n) :
    BoxAsDyadic Q := by
  intro p hp
  obtain ⟨k₀, hk₀⟩ := h p hp
  exact ⟨k₀, fun k hk => boxQuantDyadic_mono (hk₀ k hk) (hPQ k)⟩

/-- In particular, finite-horizon dyadic density implies dyadic density of the
fixed existential predicate.  This is the abstract form of the Level-2 passage
from a horizon `1 ≤ m ≤ k` to `∃ m`. -/
theorem boxAsDyadic_exists_of_family {P : ℕ → ℕ → Prop}
    (h : BoxAsDyadicFamily P) : BoxAsDyadic (fun n => ∃ k, P k n) :=
  boxAsDyadic_of_family h (fun k _n hkn => ⟨k, hkn⟩)

/-- A positive quantitative proportion supplies an actual witness in the box. -/
theorem exists_mem_of_boxQuantDyadic {k : ℕ} {p : ℝ} {P : ℕ → Prop}
    (hp : 0 < p) (h : BoxQuantDyadic k p P) :
    ∃ n ∈ dyadicBlock k, P n := by
  classical
  rw [BoxQuantDyadic] at h
  have hfrac : 0 < ((dyadicBlock k).filter P).card / (2 ^ k : ℝ) :=
    lt_of_lt_of_le hp h
  have hcardReal : 0 < (((dyadicBlock k).filter P).card : ℝ) := by
    by_contra hn
    have hzero : (((dyadicBlock k).filter P).card : ℝ) = 0 :=
      le_antisymm (le_of_not_gt hn) (by positivity)
    rw [hzero] at hfrac
    norm_num at hfrac
  have hcard : 0 < ((dyadicBlock k).filter P).card := by exact_mod_cast hcardReal
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcard
  exact ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩

/-- Asymptotic density one implies eventual existence in every sufficiently
large dyadic block.  This is an eventual-existential statement, not pointwise
truth at a prescribed integer. -/
theorem eventually_exists_mem_of_boxAsDyadic {P : ℕ → Prop}
    (h : BoxAsDyadic P) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ n ∈ dyadicBlock k, P n := by
  obtain ⟨k₀, hk₀⟩ := h (1 / 2 : ℝ) (by norm_num)
  exact ⟨k₀, fun k hk =>
    exists_mem_of_boxQuantDyadic (by norm_num) (hk₀ k hk)⟩

/-- Inverse transfer remains an explicit hypothesis. -/
theorem boxPointwise_of_boxAsDyadic {P : ℕ → Prop}
    (H : BoxPointwiseTransferHypothesis P) (h : BoxAsDyadic P) :
    BoxPointwise P :=
  H h

/-- The good and bad proportions in a dyadic block add exactly to one. -/
lemma boxQuantDyadic_good_add_bad (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (((dyadicBlock k).filter P).card : ℝ) / (2 ^ k : ℝ) +
      (((dyadicBlock k).filter (fun n => ¬ P n)).card : ℝ) / (2 ^ k : ℝ) = 1 := by
  classical
  rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not,
    card_dyadicBlock]
  norm_num [Nat.cast_pow]

/-- Inverse transfer follows from a positive-density condition on every
pointwise failure.  No-divergence is neither needed nor sufficient for this
purely measure-theoretic implication. -/
theorem boxPointwise_of_boxAsDyadic_of_failureDensity {P : ℕ → Prop}
    (H : DyadicFailureDensityHypothesis P) (h : BoxAsDyadic P) :
    BoxPointwise P := by
  classical
  intro n hn
  by_contra hPn
  obtain ⟨δ, hδ, k₀, hk₀⟩ := H n hn hPn
  obtain ⟨k₁, hk₁⟩ := h (1 - δ / 2) (by linarith)
  let k := max k₀ k₁
  have hbad := hk₀ k (le_max_left k₀ k₁)
  have hgood := hk₁ k (le_max_right k₀ k₁)
  rw [BoxQuantDyadic] at hgood
  have hsum := boxQuantDyadic_good_add_bad k P
  dsimp only [k] at hbad hgood hsum
  linarith

/-- From scale `2` onwards, every member of a dyadic block differs from `2`. -/
lemma ne_two_of_mem_dyadicBlock {k n : ℕ} (hk : 2 ≤ k)
    (hn : n ∈ dyadicBlock k) : n ≠ 2 := by
  have hlo := lower_le_of_mem_dyadicBlock hn
  have hpow : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  norm_num at hpow
  omega

/-- A concrete density-one predicate which is false at the positive integer `2`. -/
theorem boxAsDyadic_ne_two : BoxAsDyadic (fun n => n ≠ 2) := by
  intro p hp
  refine ⟨2, fun k hk => boxQuantDyadic_of_forall hp.le ?_⟩
  intro n hn
  exact ne_two_of_mem_dyadicBlock hk hn

theorem not_boxPointwise_ne_two : ¬ BoxPointwise (fun n => n ≠ 2) := by
  intro h
  exact h 2 (by omega) rfl

/-- The inverse modal transfer is false even if every positive accelerated orbit
is assumed bounded: the arbitrary predicate in the counterexample is independent
of the orbit hypothesis. -/
theorem exists_boxAsDyadic_not_boxPointwise_of_noDivergentOrbit
    (_hD : NoDivergentOrbitHypothesis) :
    ∃ P : ℕ → Prop, BoxAsDyadic P ∧ ¬ BoxPointwise P :=
  ⟨fun n => n ≠ 2, boxAsDyadic_ne_two, not_boxPointwise_ne_two⟩

/-- Consequently there is no universal inverse-transfer theorem. -/
theorem not_universal_boxPointwise_transfer :
    ¬ (∀ P : ℕ → Prop, BoxAsDyadic P → BoxPointwise P) := by
  intro H
  exact not_boxPointwise_ne_two (H _ boxAsDyadic_ne_two)

end CollatzLevel3Modal

#print axioms CollatzLevel3Modal.boxAsDyadic_of_boxPointwise
#print axioms CollatzLevel3Modal.boxQuantDyadic_mono
#print axioms CollatzLevel3Modal.boxAsDyadic_mono
#print axioms CollatzLevel3Modal.boxAsDyadic_of_family
#print axioms CollatzLevel3Modal.boxAsDyadic_exists_of_family
#print axioms CollatzLevel3Modal.exists_mem_of_boxQuantDyadic
#print axioms CollatzLevel3Modal.eventually_exists_mem_of_boxAsDyadic
#print axioms CollatzLevel3Modal.boxPointwise_of_boxAsDyadic
#print axioms CollatzLevel3Modal.boxQuantDyadic_good_add_bad
#print axioms CollatzLevel3Modal.boxPointwise_of_boxAsDyadic_of_failureDensity
#print axioms CollatzLevel3Modal.boxAsDyadic_ne_two
#print axioms CollatzLevel3Modal.exists_boxAsDyadic_not_boxPointwise_of_noDivergentOrbit
#print axioms CollatzLevel3Modal.not_universal_boxPointwise_transfer
