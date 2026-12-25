import Mathlib

set_option warningAsError true

/-!
# Sharp correction bounds for accelerated-Collatz parity words

An odd step at time `i` updates the correction by `c ↦ 3 * c + 2 ^ i`;
an even step leaves it unchanged. The scaled Level 3 correction bound is
attained by every word consisting of an even prefix followed by an odd suffix.
Consequently the bound is optimal for every pair `(k, S)` with `S ≤ k`.

The final closed-orbit estimate retains the `+ 2 ^ k` on the left of the
correction bound. Dropping that summand gives a strictly weaker numerator.
No claim about existence or nonexistence of Collatz cycles is made.
-/

namespace CollatzLevel6Correction

/-- Number of odd steps in a finite Boolean parity word. -/
def oddCount (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCount ω k + if ω k then 1 else 0

/-- The Böhm--Sontacchi additive correction of a finite parity word. -/
def correction (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if ω k then 3 * correction ω k + 2 ^ k else correction ω k

@[simp] theorem oddCount_zero (ω : ℕ → Bool) : oddCount ω 0 = 0 := rfl

@[simp] theorem correction_zero (ω : ℕ → Bool) : correction ω 0 = 0 := rfl

theorem oddCount_succ (ω : ℕ → Bool) (k : ℕ) :
    oddCount ω (k + 1) = oddCount ω k + if ω k then 1 else 0 := rfl

theorem correction_succ (ω : ℕ → Bool) (k : ℕ) :
    correction ω (k + 1) =
      if ω k then 3 * correction ω k + 2 ^ k else correction ω k := rfl

theorem oddCount_succ_of_odd (ω : ℕ → Bool) {k : ℕ} (hk : ω k = true) :
    oddCount ω (k + 1) = oddCount ω k + 1 := by
  simp [oddCount_succ, hk]

theorem oddCount_succ_of_even (ω : ℕ → Bool) {k : ℕ} (hk : ω k = false) :
    oddCount ω (k + 1) = oddCount ω k := by
  simp [oddCount_succ, hk]

theorem correction_succ_of_odd (ω : ℕ → Bool) {k : ℕ} (hk : ω k = true) :
    correction ω (k + 1) = 3 * correction ω k + 2 ^ k := by
  simp [correction_succ, hk]

theorem correction_succ_of_even (ω : ℕ → Bool) {k : ℕ} (hk : ω k = false) :
    correction ω (k + 1) = correction ω k := by
  simp [correction_succ, hk]

theorem oddCount_le_length (ω : ℕ → Bool) (k : ℕ) : oddCount ω k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [oddCount_succ]
      split <;> omega

theorem oddCount_eq_zero_of_all_even (ω : ℕ → Bool) {k : ℕ}
    (h : ∀ i < k, ω i = false) : oddCount ω k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk : ω k = false := h k (Nat.lt_succ_self k)
      have hprev : oddCount ω k = 0 :=
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
      rw [oddCount_succ_of_even ω hk, hprev]

theorem correction_eq_zero_of_all_even (ω : ℕ → Bool) {k : ℕ}
    (h : ∀ i < k, ω i = false) : correction ω k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk : ω k = false := h k (Nat.lt_succ_self k)
      have hprev : correction ω k = 0 :=
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
      rw [correction_succ_of_even ω hk, hprev]

/-- Every odd entry is followed only by odd entries in the prefix. -/
def OddSuffix (ω : ℕ → Bool) (k : ℕ) : Prop :=
  ∀ {i j : ℕ}, i < j → j < k → ω i = true → ω j = true

theorem all_even_of_oddCount_eq_zero (ω : ℕ → Bool) {k : ℕ}
    (h : oddCount ω k = 0) : ∀ i < k, ω i = false := by
  induction k with
  | zero => intros i hi; omega
  | succ k ih =>
      have hk : ω k = false := by
        apply Bool.eq_false_of_not_eq_true
        intro hktrue
        rw [oddCount_succ_of_odd ω hktrue] at h
        omega
      have hprev : oddCount ω k = 0 := by rwa [oddCount_succ_of_even ω hk] at h
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
      · exact ih hprev i hik
      · exact hk

theorem correction_pos_of_oddCount_pos (ω : ℕ → Bool) {k : ℕ}
    (hS : 0 < oddCount ω k) : 0 < correction ω k := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases hk : ω k = true
      · rw [correction_succ_of_odd ω hk]
        positivity
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        rw [correction_succ_of_even ω hkfalse]
        apply ih
        rwa [oddCount_succ_of_even ω hkfalse] at hS

theorem oddSuffix_succ_of_odd (ω : ℕ → Bool) {k : ℕ} (hk : ω k = true) :
    OddSuffix ω (k + 1) ↔ OddSuffix ω k := by
  constructor
  · intro h i j hij hjk hwi
    exact h hij (Nat.lt_trans hjk (Nat.lt_succ_self k)) hwi
  · intro h i j hij hjk hwi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hj | rfl
    · exact h hij hj hwi
    · exact hk

theorem oddSuffix_succ_of_even (ω : ℕ → Bool) {k : ℕ} (hk : ω k = false) :
    OddSuffix ω (k + 1) ↔ ∀ i < k, ω i = false := by
  constructor
  · intro h i hi
    apply Bool.eq_false_of_not_eq_true
    intro hwi
    have hlast := h hi (Nat.lt_succ_self k) hwi
    rw [hk] at hlast
    contradiction
  · intro h i j hij hjk hwi
    have hik : i < k := by omega
    have hi := h i hik
    rw [hwi] at hi
    contradiction

/-- The word whose entries from time `d` onwards are odd. -/
def suffixFrom (d : ℕ) (i : ℕ) : Bool := decide (d ≤ i)

@[simp] theorem suffixFrom_apply (d i : ℕ) : suffixFrom d i = decide (d ≤ i) := rfl

theorem oddCount_suffixFrom_self (d : ℕ) : oddCount (suffixFrom d) d = 0 := by
  apply oddCount_eq_zero_of_all_even
  intro i hi
  simp [suffixFrom, Nat.not_le.mpr hi]

theorem correction_suffixFrom_self (d : ℕ) : correction (suffixFrom d) d = 0 := by
  apply correction_eq_zero_of_all_even
  intro i hi
  simp [suffixFrom, Nat.not_le.mpr hi]

/-- Exact correction and odd count for `d` even steps followed by `r` odd steps. -/
theorem suffixFrom_eval (d r : ℕ) :
    oddCount (suffixFrom d) (d + r) = r ∧
      correction (suffixFrom d) (d + r) + 2 ^ (d + r) = 3 ^ r * 2 ^ d := by
  induction r with
  | zero =>
      constructor
      · simpa using oddCount_suffixFrom_self d
      · simp only [Nat.add_zero, pow_zero, one_mul]
        rw [correction_suffixFrom_self]
        simp
  | succ r ih =>
      have hbit : suffixFrom d (d + r) = true := by simp [suffixFrom]
      have hlen : d + (r + 1) = (d + r) + 1 := by omega
      constructor
      · rw [hlen, oddCount_succ_of_odd _ hbit, ih.1]
      · rw [hlen, correction_succ_of_odd _ hbit]
        calc
          3 * correction (suffixFrom d) (d + r) + 2 ^ (d + r) + 2 ^ (d + r + 1) =
              3 * (correction (suffixFrom d) (d + r) + 2 ^ (d + r)) := by
                simp only [pow_succ]
                ring
          _ = 3 * (3 ^ r * 2 ^ d) := by rw [ih.2]
          _ = 3 ^ (r + 1) * 2 ^ d := by simp only [pow_succ]; ring

/-- Subtraction-free scaled correction bound, identical in form to Level 3. -/
theorem correction_scaled_bound (ω : ℕ → Bool) (k : ℕ) :
    2 ^ oddCount ω k * (correction ω k + 2 ^ k) ≤ 3 ^ oddCount ω k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hk : ω k = true
      · rw [oddCount_succ_of_odd ω hk, correction_succ_of_odd ω hk]
        calc
          2 ^ (oddCount ω k + 1) *
                (3 * correction ω k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                simp only [pow_succ]
                ring
          _ ≤ 6 * (3 ^ oddCount ω k * 2 ^ k) := Nat.mul_le_mul_left 6 ih
          _ = 3 ^ (oddCount ω k + 1) * 2 ^ (k + 1) := by
                simp only [pow_succ]
                ring
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        rw [oddCount_succ_of_even ω hkfalse, correction_succ_of_even ω hkfalse]
        calc
          2 ^ oddCount ω k * (correction ω k + 2 ^ (k + 1)) ≤
              2 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                simp only [pow_succ]
                nlinarith [Nat.zero_le (2 ^ oddCount ω k * correction ω k)]
          _ ≤ 2 * (3 ^ oddCount ω k * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 3 ^ oddCount ω k * 2 ^ (k + 1) := by
                simp only [pow_succ]
                ring

/-- Conventional form of the correction bound. -/
theorem correction_bound (ω : ℕ → Bool) (k : ℕ) :
    correction ω k + 2 ^ k ≤ 3 ^ oddCount ω k * 2 ^ (k - oddCount ω k) := by
  have hcount : oddCount ω k ≤ k := oddCount_le_length ω k
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ oddCount ω k) _ (by positivity)
  calc
    2 ^ oddCount ω k * (correction ω k + 2 ^ k) ≤ 3 ^ oddCount ω k * 2 ^ k :=
      correction_scaled_bound ω k
    _ = 2 ^ oddCount ω k * (3 ^ oddCount ω k * 2 ^ (k - oddCount ω k)) := by
      have hpow : 2 ^ oddCount ω k * 2 ^ (k - oddCount ω k) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      ring

/-- Equality in the scaled bound characterizes precisely the words whose odd
entries form a suffix. In particular, an even step after a positive correction
makes the inequality strict. -/
theorem correction_scaled_bound_eq_iff_oddSuffix (ω : ℕ → Bool) (k : ℕ) :
    2 ^ oddCount ω k * (correction ω k + 2 ^ k) = 3 ^ oddCount ω k * 2 ^ k ↔
      OddSuffix ω k := by
  induction k with
  | zero => simp [OddSuffix]
  | succ k ih =>
      by_cases hk : ω k = true
      · rw [oddCount_succ_of_odd ω hk, correction_succ_of_odd ω hk,
          oddSuffix_succ_of_odd ω hk, ← ih]
        constructor
        · intro h
          have hmul :
              6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) =
                6 * (3 ^ oddCount ω k * 2 ^ k) := by
            calc
              6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) =
                  2 ^ (oddCount ω k + 1) *
                    (3 * correction ω k + 2 ^ k + 2 ^ (k + 1)) := by
                      simp only [pow_succ]
                      ring
              _ = 3 ^ (oddCount ω k + 1) * 2 ^ (k + 1) := h
              _ = 6 * (3 ^ oddCount ω k * 2 ^ k) := by
                      simp only [pow_succ]
                      ring
          omega
        · intro h
          calc
            2 ^ (oddCount ω k + 1) * (3 * correction ω k + 2 ^ k + 2 ^ (k + 1)) =
                6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                  simp only [pow_succ]
                  ring
            _ = 6 * (3 ^ oddCount ω k * 2 ^ k) := by rw [h]
            _ = 3 ^ (oddCount ω k + 1) * 2 ^ (k + 1) := by
                  simp only [pow_succ]
                  ring
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        rw [oddCount_succ_of_even ω hkfalse, correction_succ_of_even ω hkfalse,
          oddSuffix_succ_of_even ω hkfalse]
        constructor
        · intro h
          have hcount : oddCount ω k = 0 := by
            by_contra hne
            have hS : 0 < oddCount ω k := Nat.pos_of_ne_zero hne
            have hC : 0 < correction ω k := correction_pos_of_oddCount_pos ω hS
            have hpow : 0 < 2 ^ oddCount ω k := pow_pos (by norm_num) _
            have hprev := correction_scaled_bound ω k
            have hlt : 2 ^ oddCount ω k * (correction ω k + 2 ^ (k + 1)) <
                3 ^ oddCount ω k * 2 ^ (k + 1) := by
              calc
                2 ^ oddCount ω k * (correction ω k + 2 ^ (k + 1)) <
                    2 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                      simp only [pow_succ]
                      nlinarith [Nat.mul_pos hpow hC]
                _ ≤ 2 * (3 ^ oddCount ω k * 2 ^ k) := Nat.mul_le_mul_left 2 hprev
                _ = 3 ^ oddCount ω k * 2 ^ (k + 1) := by
                      simp only [pow_succ]
                      ring
            exact (Nat.ne_of_lt hlt) h
          exact all_even_of_oddCount_eq_zero ω hcount
        · intro h
          have hcount : oddCount ω k = 0 := oddCount_eq_zero_of_all_even ω h
          have hC : correction ω k = 0 := correction_eq_zero_of_all_even ω h
          simp [hcount, hC]

/-- Equality in the conventional bound has the same odd-suffix characterization. -/
theorem correction_bound_eq_iff_oddSuffix (ω : ℕ → Bool) (k : ℕ) :
    correction ω k + 2 ^ k = 3 ^ oddCount ω k * 2 ^ (k - oddCount ω k) ↔
      OddSuffix ω k := by
  have hcount : oddCount ω k ≤ k := oddCount_le_length ω k
  have hpow : 2 ^ oddCount ω k * 2 ^ (k - oddCount ω k) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  constructor
  · intro h
    apply (correction_scaled_bound_eq_iff_oddSuffix ω k).mp
    calc
      2 ^ oddCount ω k * (correction ω k + 2 ^ k) =
          2 ^ oddCount ω k * (3 ^ oddCount ω k * 2 ^ (k - oddCount ω k)) := by rw [h]
      _ = 3 ^ oddCount ω k * 2 ^ k := by rw [← hpow]; ring
  · intro h
    have hs := (correction_scaled_bound_eq_iff_oddSuffix ω k).mpr h
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ oddCount ω k)
    calc
      2 ^ oddCount ω k * (correction ω k + 2 ^ k) = 3 ^ oddCount ω k * 2 ^ k := hs
      _ = 2 ^ oddCount ω k * (3 ^ oddCount ω k * 2 ^ (k - oddCount ω k)) := by
        rw [← hpow]
        ring

/-- The conventional correction bound is equality for every even-prefix/odd-suffix word. -/
theorem correction_bound_attained (d r : ℕ) :
    correction (suffixFrom d) (d + r) + 2 ^ (d + r) =
      3 ^ oddCount (suffixFrom d) (d + r) *
        2 ^ ((d + r) - oddCount (suffixFrom d) (d + r)) := by
  have h := suffixFrom_eval d r
  rw [h.1]
  simpa using h.2

/-- The scaled bound is likewise attained for every `d` and `r`. -/
theorem correction_scaled_bound_attained (d r : ℕ) :
    2 ^ oddCount (suffixFrom d) (d + r) *
        (correction (suffixFrom d) (d + r) + 2 ^ (d + r)) =
      3 ^ oddCount (suffixFrom d) (d + r) * 2 ^ (d + r) := by
  have h := suffixFrom_eval d r
  rw [h.1, h.2, pow_add]
  ring

/-- An explicit optimality/cancellation witness: `C = 20 > 3 ^ S = 9`. -/
theorem correction_20_gt_three_pow_oddCount :
    correction (suffixFrom 2) 4 = 20 ∧
      oddCount (suffixFrom 2) 4 = 2 ∧
      3 ^ oddCount (suffixFrom 2) 4 < correction (suffixFrom 2) 4 := by
  norm_num [correction, oddCount, suffixFrom]

/-- Positive closed equations inherit the sharper numerator `B - 2 ^ k`.
This is a statement about the supplied equation and correction bound, not an
assertion that any nontrivial closed Collatz orbit exists. -/
theorem closed_eq_sharp_ratio_of_bound {k S n C B : ℕ} (hn : 0 < n) (hC : 0 < C)
    (hcycle : 2 ^ k * n = 3 ^ S * n + C) (hbound : C + 2 ^ k ≤ B) :
    (n : ℝ) ≤ ((B : ℝ) - 2 ^ k) / ((2 : ℝ) ^ k - 3 ^ S) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) = 3 ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hBA : (3 : ℝ) ^ S < (2 : ℝ) ^ k := by
    apply lt_of_mul_lt_mul_right _ hnR.le
    calc
      (3 : ℝ) ^ S * (n : ℝ) < (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) :=
        lt_add_of_pos_right _ hCR
      _ = (2 : ℝ) ^ k * (n : ℝ) := hcycleR.symm
  have hgap : 0 < (2 : ℝ) ^ k - 3 ^ S := sub_pos.mpr hBA
  have hdiv : (n : ℝ) = (C : ℝ) / ((2 : ℝ) ^ k - 3 ^ S) := by
    apply (eq_div_iff (ne_of_gt hgap)).2
    nlinarith
  have hboundR : (C : ℝ) + 2 ^ k ≤ (B : ℝ) := by exact_mod_cast hbound
  rw [hdiv]
  apply div_le_div_of_nonneg_right _ hgap.le
  linarith

/-- Division-free form of the same sharp closed-equation estimate. -/
theorem closed_eq_sharp_mul_of_bound {k S n C B : ℕ}
    (hcycle : 2 ^ k * n = 3 ^ S * n + C) (hbound : C + 2 ^ k ≤ B) :
    (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) + 2 ^ k ≤ (B : ℝ) := by
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) = 3 ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hboundR : (C : ℝ) + 2 ^ k ≤ (B : ℝ) := by exact_mod_cast hbound
  nlinarith

end CollatzLevel6Correction

#print axioms CollatzLevel6Correction.suffixFrom_eval
#print axioms CollatzLevel6Correction.correction_scaled_bound
#print axioms CollatzLevel6Correction.correction_bound
#print axioms CollatzLevel6Correction.correction_scaled_bound_eq_iff_oddSuffix
#print axioms CollatzLevel6Correction.correction_bound_eq_iff_oddSuffix
#print axioms CollatzLevel6Correction.correction_bound_attained
#print axioms CollatzLevel6Correction.correction_scaled_bound_attained
#print axioms CollatzLevel6Correction.correction_20_gt_three_pow_oddCount
#print axioms CollatzLevel6Correction.closed_eq_sharp_ratio_of_bound
#print axioms CollatzLevel6Correction.closed_eq_sharp_mul_of_bound
