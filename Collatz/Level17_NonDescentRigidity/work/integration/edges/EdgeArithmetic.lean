import Mathlib

set_option warningAsError true

/-!
# Adversarial arithmetic interface for non-descent

This file is deliberately independent of the definition of the accelerated
orbit. An orbit is any sequence `x` with `x 0 = n` satisfying the affine
identity at time `k`. Thus the main lemmas can be applied after the canonical
affine recursion without creating an import or declaration-name dependency.

No strict divided inequality is asserted merely from non-descent. The file
also records counterexamples to several literal typed readings of that claim.
-/

namespace CollatzNonDescentRigidity
namespace EdgeArithmetic

/-- Non-descent on the positive times in a finite prefix. -/
def NonDescent (n k : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → n ≤ x j

/-- A prefix starting at `n` has a non-descending endpoint. At `k = 0` this
uses `x 0 = n`; the quantifier in `NonDescent` itself is vacuous. -/
theorem endpoint_of_nonDescent {n k : ℕ} {x : ℕ → ℕ}
    (hx0 : x 0 = n) (hnd : NonDescent n k x) : n ≤ x k := by
  cases k with
  | zero => simp [hx0]
  | succ k => exact hnd (k + 1) (by omega) (by omega)

/-- The denominator-free affine consequence of endpoint non-descent. -/
theorem affine_le_of_endpoint {n k S C y : ℕ}
    (hny : n ≤ y) (hAff : 2 ^ k * y = 3 ^ S * n + C) :
    2 ^ k * n ≤ 3 ^ S * n + C := by
  calc
    2 ^ k * n ≤ 2 ^ k * y := Nat.mul_le_mul_left _ hny
    _ = 3 ^ S * n + C := hAff

/-- The denominator-free affine consequence of prefix non-descent. -/
theorem affine_le_of_nonDescent {n k S C : ℕ} {x : ℕ → ℕ}
    (hx0 : x 0 = n) (hnd : NonDescent n k x)
    (hAff : 2 ^ k * x k = 3 ^ S * n + C) :
    2 ^ k * n ≤ 3 ^ S * n + C :=
  affine_le_of_endpoint (endpoint_of_nonDescent hx0 hnd) hAff

/-- Strict affine growth from a strictly larger endpoint. -/
theorem affine_lt_of_endpoint {n k S C y : ℕ}
    (hny : n < y) (hAff : 2 ^ k * y = 3 ^ S * n + C) :
    2 ^ k * n < 3 ^ S * n + C := by
  calc
    2 ^ k * n < 2 ^ k * y := mul_lt_mul_of_pos_left hny (by positivity)
    _ = 3 ^ S * n + C := hAff

/-- Equality in the affine lower bound is exactly a return. No cycle
existence assumption and no exclusion of `k = 0` are needed. -/
theorem affine_eq_iff_return {n k S C y : ℕ}
    (hAff : 2 ^ k * y = 3 ^ S * n + C) :
    2 ^ k * n = 3 ^ S * n + C ↔ y = n := by
  have h2 : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro heq
    apply mul_left_cancel₀ h2
    rw [hAff, heq]
  · rintro rfl
    exact hAff

/-- Under endpoint non-descent, strictness of the affine bound is equivalent
to strict growth of the endpoint. -/
theorem affine_lt_iff_of_endpoint {n k S C y : ℕ}
    (hny : n ≤ y) (hAff : 2 ^ k * y = 3 ^ S * n + C) :
    2 ^ k * n < 3 ^ S * n + C ↔ n < y := by
  constructor
  · intro hlt
    have hne : y ≠ n := fun hy => (ne_of_lt hlt) ((affine_eq_iff_return hAff).2 hy)
    exact lt_of_le_of_ne hny (Ne.symm hne)
  · intro hlt
    exact affine_lt_of_endpoint hlt hAff

/-- A non-return hypothesis is exactly the extra argument needed for the
strict natural affine inequality under non-descent. -/
theorem affine_lt_of_nonDescent_of_ne {n k S C : ℕ} {x : ℕ → ℕ}
    (hx0 : x 0 = n) (hnd : NonDescent n k x)
    (hne : x k ≠ n) (hAff : 2 ^ k * x k = 3 ^ S * n + C) :
    2 ^ k * n < 3 ^ S * n + C := by
  apply affine_lt_of_endpoint _ hAff
  exact lt_of_le_of_ne (endpoint_of_nonDescent hx0 hnd) (Ne.symm hne)

/-- Truncated subtraction needs no sign case in this inequality. If the
powers occur in the opposite order, the left side is simply zero. -/
theorem affine_tsub_mul_le {n k S C : ℕ}
    (hle : 2 ^ k * n ≤ 3 ^ S * n + C) :
    (2 ^ k - 3 ^ S) * n ≤ C := by
  rw [Nat.sub_mul]
  exact Nat.sub_le_of_le_add (by simpa [Nat.add_comm] using hle)

/-- Non-descent gives the natural truncated-gap inequality. -/
theorem affine_tsub_mul_le_of_nonDescent {n k S C : ℕ} {x : ℕ → ℕ}
    (hx0 : x 0 = n) (hnd : NonDescent n k x)
    (hAff : 2 ^ k * x k = 3 ^ S * n + C) :
    (2 ^ k - 3 ^ S) * n ≤ C :=
  affine_tsub_mul_le (affine_le_of_nonDescent hx0 hnd hAff)

/-- Exact integer subtraction form of the same consequence. -/
theorem affine_sub_mul_le_int {n k S C : ℕ}
    (hle : 2 ^ k * n ≤ 3 ^ S * n + C) :
    ((2 : ℤ) ^ k - (3 : ℤ) ^ S) * (n : ℤ) ≤ (C : ℤ) := by
  have hleZ : (2 : ℤ) ^ k * (n : ℤ) ≤ (3 : ℤ) ^ S * (n : ℤ) + (C : ℤ) := by
    exact_mod_cast hle
  nlinarith

/-- A sufficient drop criterion using only the correction and exponential
gap. It is valid also at `n = 0`; its hypothesis is then impossible. -/
theorem exists_drop_of_correction_lt_tsub {n k S C : ℕ} {x : ℕ → ℕ}
    (hx0 : x 0 = n) (hAff : 2 ^ k * x k = 3 ^ S * n + C)
    (hC : C < (2 ^ k - 3 ^ S) * n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ x j < n := by
  by_contra hno
  have hnd : NonDescent n k x := by
    intro j hj hjk
    by_contra! hnj
    exact hno ⟨j, hj, hjk, hnj⟩
  have hle := affine_tsub_mul_le_of_nonDescent hx0 hnd hAff
  exact (Nat.not_lt_of_ge hle) hC

/-- The requested `2 * 3^S ≤ 2^k`, `C < 3^S*n` drop criterion.
Neither `n ≥ 3` nor `k > 0` is needed. -/
theorem exists_drop_of_two_mul_le_of_correction_lt {n k S C : ℕ} {x : ℕ → ℕ}
    (hx0 : x 0 = n) (hAff : 2 ^ k * x k = 3 ^ S * n + C)
    (hgap : 2 * 3 ^ S ≤ 2 ^ k) (hC : C < 3 ^ S * n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ x j < n := by
  by_contra hno
  have hnd : NonDescent n k x := by
    intro j hj hjk
    by_contra! hnj
    exact hno ⟨j, hj, hjk, hnj⟩
  have hle := affine_le_of_nonDescent hx0 hnd hAff
  have hgapn : 2 * (3 ^ S * n) ≤ 2 ^ k * n := by
    have hm := Nat.mul_le_mul_right n hgap
    simpa [Nat.mul_assoc] using hm
  nlinarith

/-- Convert the subtraction-free correction bound to its conventional
truncated-subtraction form. This includes `k = S = C = 0`. -/
theorem correction_le_tsub_mul_of_add_two_pow_le {k S C : ℕ}
    (hSk : S ≤ k) (h : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    C ≤ (3 ^ S - 2 ^ S) * 2 ^ (k - S) := by
  have hpow : 2 ^ S * 2 ^ (k - S) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  rw [Nat.sub_mul, hpow]
  omega

/-- Undivided integer replacement for every divided non-strict formula. -/
theorem affine_le_int {n k S C : ℕ}
    (hle : 2 ^ k * n ≤ 3 ^ S * n + C) :
    (2 : ℤ) ^ k * (n : ℤ) ≤ (3 : ℤ) ^ S * (n : ℤ) + (C : ℤ) := by
  exact_mod_cast hle

/-- Exact rational factored form of non-descent. Positivity of `n` is
essential, both mathematically and for Lean's total division at zero. -/
theorem affine_le_rat_factored {n k S C : ℕ} (hn : 0 < n)
    (hle : 2 ^ k * n ≤ 3 ^ S * n + C) :
    (2 : ℚ) ^ k ≤
      (3 : ℚ) ^ S * (1 + (C : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) := by
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hleQ : (2 : ℚ) ^ k * (n : ℚ) ≤ (3 : ℚ) ^ S * (n : ℚ) + (C : ℚ) := by
    exact_mod_cast hle
  have h3 : (3 : ℚ) ^ S ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    (2 : ℚ) ^ k = (2 : ℚ) ^ k * (n : ℚ) / (n : ℚ) := by
      field_simp [ne_of_gt hnQ]
    _ ≤ ((3 : ℚ) ^ S * (n : ℚ) + (C : ℚ)) / (n : ℚ) :=
      (div_le_div_iff_of_pos_right hnQ).2 hleQ
    _ = (3 : ℚ) ^ S * (1 + (C : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) := by
      field_simp [ne_of_gt hnQ, h3]

/-- Strict rational form, with the strict affine inequality as an explicit
additional hypothesis rather than an unsupported consequence of non-descent. -/
theorem affine_lt_rat_factored {n k S C : ℕ} (hn : 0 < n)
    (hlt : 2 ^ k * n < 3 ^ S * n + C) :
    (2 : ℚ) ^ k <
      (3 : ℚ) ^ S * (1 + (C : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) := by
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hltQ : (2 : ℚ) ^ k * (n : ℚ) < (3 : ℚ) ^ S * (n : ℚ) + (C : ℚ) := by
    exact_mod_cast hlt
  have h3 : (3 : ℚ) ^ S ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    (2 : ℚ) ^ k = (2 : ℚ) ^ k * (n : ℚ) / (n : ℚ) := by
      field_simp [ne_of_gt hnQ]
    _ < ((3 : ℚ) ^ S * (n : ℚ) + (C : ℚ)) / (n : ℚ) :=
      (div_lt_div_iff_of_pos_right hnQ).2 hltQ
    _ = (3 : ℚ) ^ S * (1 + (C : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) := by
      field_simp [ne_of_gt hnQ, h3]

/-- At `n = 3`, `k = S = C = 0`, non-descent is vacuous and the requested
strict factored inequality is false: both sides are one. -/
theorem strict_factored_rat_fails_at_zero_period :
    ¬ ((2 : ℚ) ^ 0 <
      (3 : ℚ) ^ 0 * (1 + (0 : ℚ) / ((3 : ℚ) ^ 0 * (3 : ℚ)))) := by
  norm_num

/-- At `n = 0`, `k = 1`, `S = C = 0`, even non-strict divided rational form
fails. Lean's `0 / 0 = 0` makes the right side one while the left side is two. -/
theorem nonstrict_factored_rat_fails_at_zero_start :
    ¬ ((2 : ℚ) ^ 1 ≤
      (3 : ℚ) ^ 0 * (1 + (0 : ℚ) / ((3 : ℚ) ^ 0 * (0 : ℚ)))) := by
  norm_num

/-- Natural division is not a substitute for the rational factored formula.
This is the arithmetic of the trivial accelerated cycle `n = 1`, `k = 2`,
`S = C = 1`: the left side is four and the right side is three. -/
theorem nonstrict_factored_nat_div_fails_on_trivial_cycle :
    ¬ (2 ^ 2 ≤ 3 ^ 1 * (1 + 1 / (3 ^ 1 * 1))) := by
  norm_num

/-- Integer Euclidean division has the same counterexample as natural
division. -/
theorem nonstrict_factored_int_div_fails_on_trivial_cycle :
    ¬ ((2 : ℤ) ^ 2 ≤ (3 : ℤ) ^ 1 * (1 + (1 : ℤ) / ((3 : ℤ) ^ 1 * 1))) := by
  norm_num

/-- The trivial-cycle arithmetic also shows why non-descent alone cannot
upgrade the affine inequality to strictness. -/
theorem trivial_cycle_affine_equality :
    (2 : ℕ) ^ 2 * 1 = 3 ^ 1 * 1 + 1 := by
  norm_num

end EdgeArithmetic
end CollatzNonDescentRigidity
