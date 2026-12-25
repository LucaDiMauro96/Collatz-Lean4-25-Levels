import Mathlib

/-!
# Finite Lyapunov estimates for Korec's sublinear descent theorem

This autonomous file proves the deterministic part of the dyadic-block Korec
argument for the shortcut Collatz map.  It makes no global Collatz claim.
The elementary orbit estimates were independently checked against the
Apache-2.0 `azadveersingh/korec-lean` file `formal/Collatz/Korec.lean`
(https://github.com/azadveersingh/korec-lean); this is a modified standalone
implementation for Lean 4.33.1/Mathlib.

There are two thresholds, and confusing them reverses the binomial tail.
If `S` is the number of odd steps, the no-descent hypothesis gives a lower
bound involving `beta theta = theta * log 2 / log 3`, which exceeds `1/2`.
The exact complementary even-step threshold is `1-beta theta`.  The auxiliary
`c theta = (1-theta) * log 2 / log 3` requested in the brief is also proved to
lie below `1/2`, but it is not equal to `1-beta theta`: their sum with
`beta theta` is `log 2 / log 3`, not one.  The rare event used here is therefore
the high odd-count tail (equivalently, the low even-count tail), not an upper
binomial tail at `c theta`.
-/

namespace CollatzSublinearEntropy

open Function

/-- Korec's exponent threshold `log 3 / log 4`. -/
noncomputable def thetaKorec : ℝ := Real.log 3 / (2 * Real.log 2)

/-- The critical odd-step frequency. -/
noncomputable def korecBeta (θ : ℝ) : ℝ := θ * Real.log 2 / Real.log 3

/-- The complementary critical even-step frequency. -/
noncomputable def korecC (θ : ℝ) : ℝ := (1 - θ) * Real.log 2 / Real.log 3

/-- The shortcut map: divide an even input by two, and perform an odd step
followed immediately by one division by two. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The number of odd entries among the first `k` shortcut iterates. -/
def oddCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCount n k + T^[k] n % 2

/-- The number of even entries in the same finite prefix. -/
def evenCount (n : ℕ) (k : ℕ) : ℕ := k - oddCount n k

/-- No iterate at a time in `Icc 1 k` is strictly below `n^θ`. -/
def NoSublinearDescent (θ : ℝ) (n k : ℕ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ k → ¬ ((T^[m] n : ℕ) : ℝ) < (n : ℝ) ^ θ

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma thetaKorec_pos : 0 < thetaKorec := by
  exact div_pos log_three_pos (mul_pos (by norm_num) log_two_pos)

lemma thetaKorec_lt_one : thetaKorec < 1 := by
  rw [thetaKorec, div_lt_one (mul_pos (by norm_num) log_two_pos)]
  have h := Real.log_lt_log (show (0 : ℝ) < 3 by norm_num)
    (show (3 : ℝ) < 2 ^ 2 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h ⊢
  exact h

lemma korecBeta_add_korecC (θ : ℝ) :
    korecBeta θ + korecC θ = Real.log 2 / Real.log 3 := by
  unfold korecBeta korecC
  field_simp [ne_of_gt log_three_pos]
  ring

lemma korecBeta_eq_ratio_sub_korecC (θ : ℝ) :
    korecBeta θ = Real.log 2 / Real.log 3 - korecC θ := by
  have h := korecBeta_add_korecC θ
  linarith

lemma thetaKorec_beta : korecBeta thetaKorec = 1 / 2 := by
  unfold korecBeta thetaKorec
  field_simp [ne_of_gt log_two_pos, ne_of_gt log_three_pos]

lemma thetaKorec_c :
    korecC thetaKorec = Real.log 2 / Real.log 3 - 1 / 2 := by
  have h := korecBeta_add_korecC thetaKorec
  rw [thetaKorec_beta] at h
  linarith

lemma korecBeta_sub_half (θ : ℝ) :
    korecBeta θ - 1 / 2 =
      (θ - thetaKorec) * (Real.log 2 / Real.log 3) := by
  unfold korecBeta thetaKorec
  field_simp [ne_of_gt log_two_pos, ne_of_gt log_three_pos]

lemma half_lt_korecBeta {θ : ℝ} (hθ : thetaKorec < θ) : 1 / 2 < korecBeta θ := by
  have hpos : 0 < Real.log 2 / Real.log 3 := div_pos log_two_pos log_three_pos
  have hmul : 0 < (θ - thetaKorec) * (Real.log 2 / Real.log 3) :=
    mul_pos (sub_pos.mpr hθ) hpos
  have h := korecBeta_sub_half θ
  linarith

lemma korecBeta_lt_one {θ : ℝ} (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    korecBeta θ < 1 := by
  have hθ0 : 0 < θ := thetaKorec_pos.trans hθ
  have hlog : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [korecBeta, div_lt_one log_three_pos]
  have hmul := mul_lt_mul_of_pos_right hθ1 log_two_pos
  nlinarith

lemma korecC_pos {θ : ℝ} (_hθ : thetaKorec < θ) (hθ1 : θ < 1) : 0 < korecC θ := by
  exact div_pos (mul_pos (sub_pos.mpr hθ1) log_two_pos) log_three_pos

lemma half_lt_thetaKorec : (1 / 2 : ℝ) < thetaKorec := by
  rw [thetaKorec, lt_div_iff₀ (mul_pos (by norm_num) log_two_pos)]
  have hlog := Real.log_lt_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) < 3 by norm_num)
  nlinarith

lemma korecC_lt_half {θ : ℝ} (hθ : thetaKorec < θ) : korecC θ < 1 / 2 := by
  have hθhalf : (1 / 2 : ℝ) < θ := half_lt_thetaKorec.trans hθ
  have hlog : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [korecC, div_lt_iff₀ log_three_pos]
  have hmul := mul_lt_mul_of_pos_right (sub_lt_sub_left hθhalf 1) log_two_pos
  nlinarith

lemma korecC_mem_Ioo {θ : ℝ} (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    korecC θ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨korecC_pos hθ hθ1, korecC_lt_half hθ⟩

@[simp] lemma oddCount_zero (n : ℕ) : oddCount n 0 = 0 := rfl

lemma oddCount_succ (n k : ℕ) :
    oddCount n (k + 1) = oddCount n k + T^[k] n % 2 := rfl

lemma oddCount_le_length (n : ℕ) : ∀ k, oddCount n k ≤ k
  | 0 => by simp
  | k + 1 => by
      rw [oddCount_succ]
      have hmodlt : T^[k] n % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have ih := oddCount_le_length n k
      omega

lemma evenCount_add_oddCount (n k : ℕ) : evenCount n k + oddCount n k = k := by
  exact Nat.sub_add_cancel (oddCount_le_length n k)

lemma evenCount_cast (n k : ℕ) :
    (evenCount n k : ℝ) = (k : ℝ) - (oddCount n k : ℝ) := by
  rw [evenCount, Nat.cast_sub (oddCount_le_length n k)]

lemma two_pow_mul_T_iterate_add_le (n : ℕ) : ∀ k,
    2 ^ k * T^[k] n + 2 ^ k ≤ 3 ^ oddCount n k * (n + 2 ^ k)
  | 0 => by simp [oddCount]
  | k + 1 => by
      have ih := two_pow_mul_T_iterate_add_le n k
      rw [Function.iterate_succ_apply', oddCount_succ, pow_succ 2 k, pow_add]
      generalize T^[k] n = y at ih ⊢
      generalize 2 ^ k = P at ih ⊢
      have hE : 1 ≤ 3 ^ oddCount n k := Nat.one_le_pow _ _ (by norm_num)
      generalize 3 ^ oddCount n k = E at ih hE ⊢
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy
      · obtain ⟨z, rfl⟩ : ∃ z, y = 2 * z := ⟨y / 2, by omega⟩
        rw [show T (2 * z) = z by simp [T], hy, pow_zero, mul_one]
        nlinarith [Nat.mul_le_mul_right P hE]
      · obtain ⟨z, rfl⟩ : ∃ z, y = 2 * z + 1 := ⟨y / 2, by omega⟩
        rw [show T (2 * z + 1) = 3 * z + 2 by unfold T; split_ifs <;> omega,
          hy, pow_one]
        nlinarith [Nat.zero_le (E * P)]

/-- On a dyadic block of length `2^k`, the `k`-th iterate is bounded only by
the odd count, uniformly in the starting point. -/
lemma T_iterate_lt_three_pow {n k : ℕ} (hn : n < 2 ^ (k + 1)) :
    T^[k] n < 3 ^ (oddCount n k + 1) := by
  have hbound := two_pow_mul_T_iterate_add_le n k
  have hP : 0 < 2 ^ k := by positivity
  have hE : 0 < 3 ^ oddCount n k := by positivity
  rw [pow_succ] at hn ⊢
  have hright : 3 ^ oddCount n k * (n + 2 ^ k) <
      3 ^ oddCount n k * (3 * 2 ^ k) := Nat.mul_lt_mul_of_pos_left (by omega) hE
  have hleft : 2 ^ k * T^[k] n < 2 ^ k * (3 ^ oddCount n k * 3) := by
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left hleft

lemma two_rpow_theta_mul (θ : ℝ) (k : ℕ) :
    (2 : ℝ) ^ (θ * (k : ℝ)) = (((2 ^ k : ℕ) : ℝ)) ^ θ := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

lemma T_iterate_cast_lt_three_pow {n k : ℕ} (hn : n < 2 ^ (k + 1)) :
    ((T^[k] n : ℕ) : ℝ) < (3 : ℝ) ^ (oddCount n k + 1) := by
  exact_mod_cast T_iterate_lt_three_pow hn

/-- If the odd-count bound is at most `2^(theta*k)`, then time `k` is a
witness of sublinear descent. -/
lemma descent_at_of_three_pow_le {θ : ℝ} (hθ : 0 ≤ θ) {n k : ℕ}
    (hnlo : 2 ^ k ≤ n) (hnhi : n < 2 ^ (k + 1))
    (h3 : (3 : ℝ) ^ (oddCount n k + 1) ≤ (2 : ℝ) ^ (θ * (k : ℝ))) :
    ((T^[k] n : ℕ) : ℝ) < (n : ℝ) ^ θ := by
  have ht := T_iterate_cast_lt_three_pow hnhi
  have hbase : (((2 ^ k : ℕ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hnlo
  have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ))
    hbase hθ
  rw [← two_rpow_theta_mul] at hpow
  linarith

lemma noSublinearDescent_zero (θ : ℝ) (n : ℕ) : NoSublinearDescent θ n 0 := by
  intro m hm1 hm0
  omega

/-- The finite-prefix definition is exactly the negation of existence of a
descent witness in `Icc 1 k`. -/
lemma noSublinearDescent_iff_not_exists (θ : ℝ) (n k : ℕ) :
    NoSublinearDescent θ n k ↔ ¬ ∃ m ∈ Finset.Icc 1 k,
      ((T^[m] n : ℕ) : ℝ) < (n : ℝ) ^ θ := by
  constructor
  · intro hbad
    rintro ⟨m, hm, hdesc⟩
    have hm' := Finset.mem_Icc.mp hm
    exact hbad m hm'.1 hm'.2 hdesc
  · intro h m hm1 hmk hdesc
    exact h ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmk⟩, hdesc⟩

/-- A no-descent point in the dyadic block forces the uniform orbit upper
bound to be too large for descent at time `k`.  The proof separately handles
`k=0`, where the no-descent quantifier is vacuous but `1 < 3` still holds. -/
lemma two_rpow_lt_three_pow_of_noSublinearDescent {θ : ℝ} (hθ : 0 ≤ θ)
    {n k : ℕ} (hnlo : 2 ^ k ≤ n) (hnhi : n < 2 ^ (k + 1))
    (hbad : NoSublinearDescent θ n k) :
    (2 : ℝ) ^ (θ * (k : ℝ)) < (3 : ℝ) ^ (oddCount n k + 1) := by
  by_cases hk : k = 0
  · subst k
    norm_num [oddCount]
  · by_contra! hle
    have hk1 : 1 ≤ k := by omega
    exact hbad k hk1 le_rfl (descent_at_of_three_pow_le hθ hnlo hnhi hle)

/-- Logarithmic form of the finite no-descent obstruction.  This is the sharp
odd-count threshold used by Korec's binomial estimate. -/
lemma oddCount_lower_of_noSublinearDescent {θ : ℝ} (hθ : 0 ≤ θ)
    {n k : ℕ} (hnlo : 2 ^ k ≤ n) (hnhi : n < 2 ^ (k + 1))
    (hbad : NoSublinearDescent θ n k) :
    korecBeta θ * (k : ℝ) < (oddCount n k : ℝ) + 1 := by
  have hcrit := two_rpow_lt_three_pow_of_noSublinearDescent hθ hnlo hnhi hbad
  have hlog := Real.log_lt_log (by positivity) hcrit
  rw [Real.log_rpow (by norm_num), Real.log_pow] at hlog
  rw [korecBeta, div_mul_eq_mul_div, div_lt_iff₀ log_three_pos]
  push_cast at hlog ⊢
  nlinarith

/-- Equivalent complementary even-count estimate.  Its threshold is
`1-korecBeta theta`, not `korecC theta`. -/
lemma evenCount_upper_of_noSublinearDescent {θ : ℝ} (hθ : 0 ≤ θ)
    {n k : ℕ} (hnlo : 2 ^ k ≤ n) (hnhi : n < 2 ^ (k + 1))
    (hbad : NoSublinearDescent θ n k) :
    (evenCount n k : ℝ) < (1 - korecBeta θ) * (k : ℝ) + 1 := by
  have hodd := oddCount_lower_of_noSublinearDescent hθ hnlo hnhi hbad
  rw [evenCount_cast]
  nlinarith

/-- For positive prefix length, the no-descent odd frequency is greater than
`korecBeta theta - 1/k`.  The `1/k` loss is the exact price of the uniform
additive term in the elementary orbit estimate; no floor or ceiling is used. -/
lemma oddFrequency_lower_of_noSublinearDescent {θ : ℝ} (hθ : 0 ≤ θ)
    {n k : ℕ} (hk : 0 < k) (hnlo : 2 ^ k ≤ n) (hnhi : n < 2 ^ (k + 1))
    (hbad : NoSublinearDescent θ n k) :
    korecBeta θ - 1 / (k : ℝ) < (oddCount n k : ℝ) / (k : ℝ) := by
  have hodd := oddCount_lower_of_noSublinearDescent hθ hnlo hnhi hbad
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hdiv : korecBeta θ < ((oddCount n k : ℝ) + 1) / (k : ℝ) := by
    apply (lt_div_iff₀ hkR).2
    nlinarith
  have hsplit : ((oddCount n k : ℝ) + 1) / (k : ℝ) =
      (oddCount n k : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by ring
  rw [hsplit] at hdiv
  linarith

end CollatzSublinearEntropy

#print axioms CollatzSublinearEntropy.log_two_pos
#print axioms CollatzSublinearEntropy.log_three_pos
#print axioms CollatzSublinearEntropy.thetaKorec_pos
#print axioms CollatzSublinearEntropy.thetaKorec_lt_one
#print axioms CollatzSublinearEntropy.korecBeta_add_korecC
#print axioms CollatzSublinearEntropy.korecBeta_eq_ratio_sub_korecC
#print axioms CollatzSublinearEntropy.thetaKorec_beta
#print axioms CollatzSublinearEntropy.thetaKorec_c
#print axioms CollatzSublinearEntropy.korecBeta_sub_half
#print axioms CollatzSublinearEntropy.half_lt_korecBeta
#print axioms CollatzSublinearEntropy.korecBeta_lt_one
#print axioms CollatzSublinearEntropy.korecC_pos
#print axioms CollatzSublinearEntropy.half_lt_thetaKorec
#print axioms CollatzSublinearEntropy.korecC_lt_half
#print axioms CollatzSublinearEntropy.korecC_mem_Ioo
#print axioms CollatzSublinearEntropy.oddCount_zero
#print axioms CollatzSublinearEntropy.oddCount_succ
#print axioms CollatzSublinearEntropy.oddCount_le_length
#print axioms CollatzSublinearEntropy.evenCount_add_oddCount
#print axioms CollatzSublinearEntropy.evenCount_cast
#print axioms CollatzSublinearEntropy.two_pow_mul_T_iterate_add_le
#print axioms CollatzSublinearEntropy.T_iterate_lt_three_pow
#print axioms CollatzSublinearEntropy.two_rpow_theta_mul
#print axioms CollatzSublinearEntropy.T_iterate_cast_lt_three_pow
#print axioms CollatzSublinearEntropy.descent_at_of_three_pow_le
#print axioms CollatzSublinearEntropy.noSublinearDescent_zero
#print axioms CollatzSublinearEntropy.noSublinearDescent_iff_not_exists
#print axioms CollatzSublinearEntropy.two_rpow_lt_three_pow_of_noSublinearDescent
#print axioms CollatzSublinearEntropy.oddCount_lower_of_noSublinearDescent
#print axioms CollatzSublinearEntropy.evenCount_upper_of_noSublinearDescent
#print axioms CollatzSublinearEntropy.oddFrequency_lower_of_noSublinearDescent
