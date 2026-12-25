import Mathlib

/-!
# Binary entropy and the exact binomial-term estimate

This standalone file contains no Collatz assumptions. We use Mathlib's
natural-logarithm entropy `Real.binEntropy` and normalize it to bits. The main
estimate is

`(k.choose j : ℝ) ≤ 2 ^ ((k : ℝ) * binaryEntropy (j / k))`

for every `j ≤ k`, including both endpoints. It comes from the exact fact that
one nonnegative term of the binomial expansion of `(p + (1 - p)) ^ k` is at
most the whole sum, with `p = j / k`.

No binomial-tail monotonicity is asserted here. In particular, the Korec
calculation has critical odd-step fraction `c_theta < 1 / 2`; any later tail
argument must explicitly choose the mathematically appropriate side of the
binomial distribution rather than silently replacing it by its complement.
-/

namespace CollatzSublinearEntropy

/-- Binary Shannon entropy in bits. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- The usual binomial probability mass, with the coefficient written first. -/
noncomputable def binomialTerm (k j : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j)

theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

theorem log_two_ne_zero : Real.log 2 ≠ 0 :=
  ne_of_gt log_two_pos

theorem binaryEntropy_eq (p : ℝ) :
    binaryEntropy p =
      (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2 := by
  rw [binaryEntropy, Real.binEntropy]
  simp only [Real.log_inv]
  congr 1
  ring

@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

@[simp] theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

@[simp] theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binaryEntropy, Real.binEntropy_two_inv]
  exact div_self log_two_ne_zero

@[simp] theorem binaryEntropy_one_sub (p : ℝ) :
    binaryEntropy (1 - p) = binaryEntropy p := by
  simp [binaryEntropy]

theorem binaryEntropy_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 < binaryEntropy p :=
  div_pos (Real.binEntropy_pos hp₀ hp₁) log_two_pos

theorem binaryEntropy_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ binaryEntropy p :=
  div_nonneg (Real.binEntropy_nonneg hp₀ hp₁) log_two_pos.le

/-- The global upper bound holds even for Mathlib's junk values outside `[0,1]`. -/
theorem binaryEntropy_le_one (p : ℝ) : binaryEntropy p ≤ 1 := by
  rw [binaryEntropy, div_le_one₀ log_two_pos]
  exact Real.binEntropy_le_log_two

theorem binaryEntropy_lt_one_iff {p : ℝ} :
    binaryEntropy p < 1 ↔ p ≠ 1 / 2 := by
  rw [binaryEntropy, div_lt_one₀ log_two_pos,
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
  exact Real.binEntropy_lt_log_two

theorem binaryEntropy_eq_one_iff {p : ℝ} :
    binaryEntropy p = 1 ↔ p = 1 / 2 := by
  rw [binaryEntropy, div_eq_one_iff_eq log_two_ne_zero,
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
  exact Real.binEntropy_eq_log_two

theorem binaryEntropy_eq_zero_iff {p : ℝ} :
    binaryEntropy p = 0 ↔ p = 0 ∨ p = 1 := by
  rw [binaryEntropy]
  constructor
  · intro h
    rcases div_eq_zero_iff.mp h with h | h
    · exact Real.binEntropy_eq_zero.mp h
    · exact (log_two_ne_zero h).elim
  · intro h
    exact div_eq_zero_iff.mpr (Or.inl (Real.binEntropy_eq_zero.mpr h))

@[fun_prop] theorem continuous_binaryEntropy : Continuous binaryEntropy :=
  Real.binEntropy_continuous.div_const _

/-- The binomial theorem, with the probability-mass normal form. -/
theorem sum_binomialTerm (k : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (k + 1), binomialTerm k j p = (p + (1 - p)) ^ k := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [binomialTerm]
  ring

theorem sum_binomialTerm_eq_one (k : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (k + 1), binomialTerm k j p = 1 := by
  rw [sum_binomialTerm]
  ring_nf

theorem binomialTerm_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k j : ℕ) :
    0 ≤ binomialTerm k j p := by
  unfold binomialTerm
  positivity

/-- A nonnegative term is bounded by the full binomial sum. -/
theorem binomialTerm_le_sum {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {k j : ℕ} (hjk : j ≤ k) :
    binomialTerm k j p ≤ ∑ i ∈ Finset.range (k + 1), binomialTerm k i p := by
  exact Finset.single_le_sum
    (f := fun i => binomialTerm k i p)
    (fun i hi => binomialTerm_nonneg hp₀ hp₁ k i)
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hjk))

/-- Exact one-term estimate; no Stirling approximation is involved. -/
theorem binomialTerm_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {k j : ℕ} (hjk : j ≤ k) :
    binomialTerm k j p ≤ 1 := by
  calc
    binomialTerm k j p ≤ ∑ i ∈ Finset.range (k + 1), binomialTerm k i p :=
      binomialTerm_le_sum hp₀ hp₁ hjk
    _ = 1 := sum_binomialTerm_eq_one k p

/-- Any subcollection of the row has mass at most one. -/
theorem sum_binomialTerm_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {k : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range (k + 1)) :
    ∑ j ∈ s, binomialTerm k j p ≤ 1 := by
  calc
    ∑ j ∈ s, binomialTerm k j p ≤
        ∑ j ∈ Finset.range (k + 1), binomialTerm k j p := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun i hi hhi => binomialTerm_nonneg hp₀ hp₁ k i)
    _ = 1 := sum_binomialTerm_eq_one k p

/-- Logarithm of a positive binomial term. -/
theorem log_binomialTerm {k j : ℕ} {p : ℝ}
    (hchoose : 0 < (Nat.choose k j : ℝ)) (hp : p ≠ 0) (hq : 1 - p ≠ 0) :
    Real.log (binomialTerm k j p) =
      Real.log (Nat.choose k j : ℝ) + (j : ℝ) * Real.log p +
        ((k - j : ℕ) : ℝ) * Real.log (1 - p) := by
  have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp
  have hqpow : (1 - p) ^ (k - j) ≠ 0 := pow_ne_zero _ hq
  rw [binomialTerm, Real.log_mul (mul_ne_zero (ne_of_gt hchoose) hpj) hqpow,
    Real.log_mul (ne_of_gt hchoose) hpj, Real.log_pow, Real.log_pow]

/-- Multiplication by `k` turns entropy at `j/k` into the negative log weight. -/
theorem natCast_mul_binEntropy_div {k j : ℕ} (hjk : j ≤ k) :
    (k : ℝ) * Real.binEntropy ((j : ℝ) / (k : ℝ)) =
      -((j : ℝ) * Real.log ((j : ℝ) / (k : ℝ)) +
        ((k - j : ℕ) : ℝ) * Real.log (1 - (j : ℝ) / (k : ℝ))) := by
  by_cases hk : k = 0
  · have hj : j = 0 := by omega
    subst k
    subst j
    norm_num
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    have hp : (k : ℝ) * ((j : ℝ) / (k : ℝ)) = (j : ℝ) := by
      field_simp
    have hq : (k : ℝ) * (1 - (j : ℝ) / (k : ℝ)) = ((k - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjk]
      field_simp
    calc
      (k : ℝ) * Real.binEntropy ((j : ℝ) / (k : ℝ)) =
          ((k : ℝ) * ((j : ℝ) / (k : ℝ))) *
              Real.log ((j : ℝ) / (k : ℝ))⁻¹ +
            ((k : ℝ) * (1 - (j : ℝ) / (k : ℝ))) *
              Real.log (1 - (j : ℝ) / (k : ℝ))⁻¹ := by
          rw [Real.binEntropy]
          ring
      _ = (j : ℝ) * Real.log ((j : ℝ) / (k : ℝ))⁻¹ +
            ((k - j : ℕ) : ℝ) * Real.log (1 - (j : ℝ) / (k : ℝ))⁻¹ := by
          rw [hp, hq]
      _ = -((j : ℝ) * Real.log ((j : ℝ) / (k : ℝ)) +
            ((k - j : ℕ) : ℝ) * Real.log (1 - (j : ℝ) / (k : ℝ))) := by
          rw [Real.log_inv, Real.log_inv]
          ring

/-- Interior form of the exact binomial-term entropy bound, in nats. -/
theorem choose_le_exp_mul_binEntropy_of_interior {k j : ℕ}
    (hj : 0 < j) (hjk : j < k) :
    (Nat.choose k j : ℝ) ≤
      Real.exp ((k : ℝ) * Real.binEntropy ((j : ℝ) / (k : ℝ))) := by
  have hk : 0 < k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hjkc : (j : ℝ) < k := by exact_mod_cast hjk
  set p : ℝ := (j : ℝ) / (k : ℝ)
  have hp₀ : 0 < p := div_pos hjpos hkpos
  have hp₁ : p < 1 := (div_lt_one₀ hkpos).mpr hjkc
  have hq₀ : 0 < 1 - p := sub_pos.mpr hp₁
  have hchooseNat : 0 < Nat.choose k j := Nat.choose_pos hjk.le
  have hchoose : 0 < (Nat.choose k j : ℝ) := by exact_mod_cast hchooseNat
  have hterm : 0 < binomialTerm k j p := by
    unfold binomialTerm
    positivity
  have hle : binomialTerm k j p ≤ 1 :=
    binomialTerm_le_one hp₀.le hp₁.le hjk.le
  have hlog := Real.log_le_log hterm hle
  rw [Real.log_one, log_binomialTerm hchoose (ne_of_gt hp₀) (ne_of_gt hq₀)] at hlog
  have hid := natCast_mul_binEntropy_div (k := k) (j := j) hjk.le
  have hlogchoose : Real.log (Nat.choose k j : ℝ) ≤
      (k : ℝ) * Real.binEntropy p := by
    dsimp only [p] at hid ⊢
    linarith
  calc
    (Nat.choose k j : ℝ) = Real.exp (Real.log (Nat.choose k j : ℝ)) :=
      (Real.exp_log hchoose).symm
    _ ≤ Real.exp ((k : ℝ) * Real.binEntropy p) := Real.exp_le_exp.mpr hlogchoose

/-- The entropy bound for every binomial coefficient in row `k`, in nats. -/
theorem choose_le_exp_mul_binEntropy {k j : ℕ} (hjk : j ≤ k) :
    (Nat.choose k j : ℝ) ≤
      Real.exp ((k : ℝ) * Real.binEntropy ((j : ℝ) / (k : ℝ))) := by
  by_cases hk : k = 0
  · have hj : j = 0 := by omega
    subst k
    subst j
    norm_num
  by_cases hj : j = 0
  · subst j
    simp
  by_cases hjeqk : j = k
  · subst j
    have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    simp [hkne]
  exact choose_le_exp_mul_binEntropy_of_interior (Nat.pos_of_ne_zero hj) (by omega)

/-- The natural-log coefficient bound also holds outside the row, where `choose` is zero. -/
theorem choose_le_exp_mul_binEntropy_all (k j : ℕ) :
    (Nat.choose k j : ℝ) ≤
      Real.exp ((k : ℝ) * Real.binEntropy ((j : ℝ) / (k : ℝ))) := by
  by_cases hjk : j ≤ k
  · exact choose_le_exp_mul_binEntropy hjk
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjk)]
    simp only [Nat.cast_zero]
    exact (Real.exp_pos _).le

/-- Convert the natural-log exponential to a base-two real power. -/
theorem two_rpow_mul_binaryEntropy (k : ℕ) (p : ℝ) :
    (2 : ℝ) ^ ((k : ℝ) * binaryEntropy p) =
      Real.exp ((k : ℝ) * Real.binEntropy p) := by
  rw [Real.rpow_def_of_pos (by norm_num), binaryEntropy]
  congr 1
  field_simp [log_two_ne_zero]

/-- **Exact binomial-term entropy bound in bits.** The endpoints are included. -/
theorem choose_le_two_rpow_mul_binaryEntropy {k j : ℕ} (hjk : j ≤ k) :
    (Nat.choose k j : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * binaryEntropy ((j : ℝ) / (k : ℝ))) := by
  rw [two_rpow_mul_binaryEntropy]
  exact choose_le_exp_mul_binEntropy hjk

/-- The base-two coefficient bound for arbitrary natural indices. -/
theorem choose_le_two_rpow_mul_binaryEntropy_all (k j : ℕ) :
    (Nat.choose k j : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * binaryEntropy ((j : ℝ) / (k : ℝ))) := by
  rw [two_rpow_mul_binaryEntropy]
  exact choose_le_exp_mul_binEntropy_all k j

end CollatzSublinearEntropy

#print axioms CollatzSublinearEntropy.log_two_pos
#print axioms CollatzSublinearEntropy.log_two_ne_zero
#print axioms CollatzSublinearEntropy.binaryEntropy_eq
#print axioms CollatzSublinearEntropy.binaryEntropy_zero
#print axioms CollatzSublinearEntropy.binaryEntropy_one
#print axioms CollatzSublinearEntropy.binaryEntropy_half
#print axioms CollatzSublinearEntropy.binaryEntropy_one_sub
#print axioms CollatzSublinearEntropy.binaryEntropy_pos
#print axioms CollatzSublinearEntropy.binaryEntropy_nonneg
#print axioms CollatzSublinearEntropy.binaryEntropy_le_one
#print axioms CollatzSublinearEntropy.binaryEntropy_lt_one_iff
#print axioms CollatzSublinearEntropy.binaryEntropy_eq_one_iff
#print axioms CollatzSublinearEntropy.binaryEntropy_eq_zero_iff
#print axioms CollatzSublinearEntropy.continuous_binaryEntropy
#print axioms CollatzSublinearEntropy.sum_binomialTerm
#print axioms CollatzSublinearEntropy.sum_binomialTerm_eq_one
#print axioms CollatzSublinearEntropy.binomialTerm_nonneg
#print axioms CollatzSublinearEntropy.binomialTerm_le_sum
#print axioms CollatzSublinearEntropy.binomialTerm_le_one
#print axioms CollatzSublinearEntropy.sum_binomialTerm_le_one
#print axioms CollatzSublinearEntropy.log_binomialTerm
#print axioms CollatzSublinearEntropy.natCast_mul_binEntropy_div
#print axioms CollatzSublinearEntropy.choose_le_exp_mul_binEntropy_of_interior
#print axioms CollatzSublinearEntropy.choose_le_exp_mul_binEntropy
#print axioms CollatzSublinearEntropy.choose_le_exp_mul_binEntropy_all
#print axioms CollatzSublinearEntropy.two_rpow_mul_binaryEntropy
#print axioms CollatzSublinearEntropy.choose_le_two_rpow_mul_binaryEntropy
#print axioms CollatzSublinearEntropy.choose_le_two_rpow_mul_binaryEntropy_all
