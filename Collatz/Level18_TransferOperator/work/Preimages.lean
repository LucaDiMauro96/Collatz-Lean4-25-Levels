import Mathlib

set_option warningAsError true

namespace CollatzTransferOperator

/-- The accelerated Collatz map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

lemma acceleratedStep_of_even {n : ℕ} (h : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, h]

lemma acceleratedStep_of_odd {n : ℕ} (h : Odd n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  have hn : ¬Even n := Nat.not_even_iff_odd.mpr h
  simp [acceleratedStep, hn]

/-- The modulus is coprime to the odd-step multiplier. -/
lemma coprime_three_two_pow_succ (K : ℕ) :
    Nat.Coprime 3 (2 ^ (K + 1)) := by
  have h : Nat.Coprime 3 2 := by norm_num [Nat.Coprime]
  exact h.pow_right (K + 1)

/-- A computable solution of `a * x ≡ b [MOD N]`, using CRT with
moduli `a` and `N`.  The final reduction gives the canonical residue. -/
def coprimeMulMod {a N : ℕ} (h : Nat.Coprime a N) (b : ℕ) : ℕ :=
  ((Nat.chineseRemainder h 0 b).1 / a) % N

lemma coprimeMulMod_spec {a N : ℕ} (h : Nat.Coprime a N) (b : ℕ) :
    a * coprimeMulMod h b ≡ b [MOD N] := by
  let z := Nat.chineseRemainder h 0 b
  have hz : a ∣ z.1 := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact z.2.1
  have hdiv : a * (z.1 / a) = z.1 := Nat.mul_div_cancel' hz
  change a * ((z.1 / a) % N) ≡ b [MOD N]
  have h₁ : a * ((z.1 / a) % N) ≡ a * (z.1 / a) [MOD N] :=
    (Nat.mod_modEq (z.1 / a) N).mul_left a
  have h₂ : a * (z.1 / a) ≡ b [MOD N] := by
    rw [hdiv]
    exact z.2.2
  exact h₁.trans h₂

lemma coprimeMulMod_lt {a N : ℕ} (h : Nat.Coprime a N) (b : ℕ)
    (hN : 0 < N) : coprimeMulMod h b < N :=
  Nat.mod_lt _ hN

lemma coprimeMulMod_unique {a N : ℕ} (h : Nat.Coprime a N) (b : ℕ)
    {x : ℕ} (hx : a * x ≡ b [MOD N]) :
    x ≡ coprimeMulMod h b [MOD N] := by
  apply Nat.ModEq.cancel_left_of_coprime h.symm
  exact hx.trans (coprimeMulMod_spec h b).symm

/-- The even preimage has value exactly `2 * r`. -/
def evenPreimage (K : ℕ) (r : Fin (2 ^ K)) : Fin (2 ^ (K + 1)) :=
  ⟨2 * r.val, by
    have hr := r.isLt
    rw [Nat.pow_succ]
    omega⟩

/-- The unique odd preimage.  The added modulus avoids truncated subtraction
in the congruence `3 * x ≡ 2 * r - 1`. -/
def oddPreimage (K : ℕ) (r : Fin (2 ^ K)) : Fin (2 ^ (K + 1)) :=
  ⟨coprimeMulMod (coprime_three_two_pow_succ K)
      (2 * r.val + 2 ^ (K + 1) - 1),
    coprimeMulMod_lt _ _ (Nat.two_pow_pos (K + 1))⟩

@[simp] lemma evenPreimage_val (K : ℕ) (r : Fin (2 ^ K)) :
    (evenPreimage K r).val = 2 * r.val := rfl

lemma evenPreimage_even (K : ℕ) (r : Fin (2 ^ K)) :
    Even (evenPreimage K r).val := by
  refine ⟨r.val, ?_⟩
  change 2 * r.val = r.val + r.val
  omega

lemma acceleratedStep_evenPreimage (K : ℕ) (r : Fin (2 ^ K)) :
    acceleratedStep (evenPreimage K r).val = r.val := by
  rw [acceleratedStep_of_even (evenPreimage_even K r)]
  change 2 * r.val / 2 = r.val
  omega

lemma evenPreimage_mod (K : ℕ) (r : Fin (2 ^ K)) :
    acceleratedStep (evenPreimage K r).val % 2 ^ K = r.val := by
  rw [acceleratedStep_evenPreimage]
  exact Nat.mod_eq_of_lt r.isLt

/-- The odd lift satisfies the non-truncated form of the odd-step equation. -/
lemma oddPreimage_numerator_modEq (K : ℕ) (r : Fin (2 ^ K)) :
    3 * (oddPreimage K r).val + 1 ≡ 2 * r.val [MOD 2 ^ (K + 1)] := by
  let N := 2 ^ (K + 1)
  let b := 2 * r.val + N - 1
  change 3 * coprimeMulMod (coprime_three_two_pow_succ K) b + 1 ≡
    2 * r.val [MOD N]
  have h := (coprimeMulMod_spec (coprime_three_two_pow_succ K) b).add_right 1
  have hN : 0 < N := by
    dsimp [N]
    exact Nat.two_pow_pos _
  have hb : b + 1 = 2 * r.val + N := by
    dsimp [b]
    omega
  rw [hb] at h
  have hzero : N ≡ 0 [MOD N] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl N)
  exact h.trans (Nat.ModEq.add_left (2 * r.val) hzero)

/-- Coprimality gives uniqueness directly from the odd-step congruence. -/
lemma oddPreimage_unique_modEq (K : ℕ) (r : Fin (2 ^ K)) {x : ℕ}
    (hx : 3 * x + 1 ≡ 2 * r.val [MOD 2 ^ (K + 1)]) :
    x ≡ (oddPreimage K r).val [MOD 2 ^ (K + 1)] := by
  apply Nat.ModEq.cancel_left_of_coprime (coprime_three_two_pow_succ K).symm
  apply Nat.ModEq.add_right_cancel' 1
  exact hx.trans (oddPreimage_numerator_modEq K r).symm

lemma oddPreimage_odd (K : ℕ) (r : Fin (2 ^ K)) :
    Odd (oddPreimage K r).val := by
  have h := oddPreimage_numerator_modEq K r
  have h' : 3 * (oddPreimage K r).val + 1 ≡ 2 * r.val [MOD 2 * 2 ^ K] := by
    simpa [Nat.pow_succ, Nat.mul_comm] using h
  have hp := h'.of_mul_right (2 ^ K)
  have hp0 : (3 * (oddPreimage K r).val + 1) % 2 = 0 := by
    change (3 * (oddPreimage K r).val + 1) % 2 = (2 * r.val) % 2 at hp
    rw [Nat.mul_mod] at hp
    simpa using hp
  have hEven : Even (3 * (oddPreimage K r).val + 1) :=
    Nat.even_iff.mpr hp0
  rw [← Nat.not_even_iff_odd]
  intro hx
  have h₃x : Even (3 * (oddPreimage K r).val) :=
    Nat.even_mul.mpr (Or.inr hx)
  have hnot : ¬Even (3 * (oddPreimage K r).val) :=
    Nat.even_add_one.mp hEven
  exact hnot h₃x

lemma oddPreimage_mod (K : ℕ) (r : Fin (2 ^ K)) :
    acceleratedStep (oddPreimage K r).val % 2 ^ K = r.val := by
  have h := oddPreimage_numerator_modEq K r
  have h' : 3 * (oddPreimage K r).val + 1 ≡ 2 * r.val [MOD 2 * 2 ^ K] := by
    simpa [Nat.pow_succ, Nat.mul_comm] using h
  have hxOdd := oddPreimage_odd K r
  have hx1 : (oddPreimage K r).val % 2 = 1 := Nat.odd_iff.mp hxOdd
  have hEven : Even (3 * (oddPreimage K r).val + 1) := by
    apply Nat.even_iff.mpr
    omega
  have hstep : acceleratedStep (oddPreimage K r).val ≡ r.val [MOD 2 ^ K] := by
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    rw [acceleratedStep_of_odd hxOdd, Nat.two_mul_div_two_of_even hEven]
    exact h'
  exact Nat.mod_eq_of_modEq hstep r.isLt

lemma evenPreimage_ne_oddPreimage (K : ℕ) (r : Fin (2 ^ K)) :
    evenPreimage K r ≠ oddPreimage K r := by
  intro h
  have he := evenPreimage_even K r
  have ho := oddPreimage_odd K r
  rw [h] at he
  exact (Nat.not_even_iff_odd.mpr ho) he

/-- One-step projective coherence. -/
lemma acceleratedStep_modEq_of_modEq_two_mul {n m M : ℕ}
    (h : n ≡ m [MOD 2 * M]) :
    acceleratedStep n ≡ acceleratedStep m [MOD M] := by
  have hpar : n % 2 = m % 2 := h.of_mul_right M
  have hparEven : Even n ↔ Even m := by
    simp only [Nat.even_iff, hpar]
  by_cases hn : Even n
  · have hm : Even m := hparEven.mp hn
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even hn,
      Nat.two_mul_div_two_of_even hm] using h
  · have hm : ¬Even m := fun hme => hn (hparEven.mpr hme)
    have hn1 : n % 2 = 1 := Nat.not_even_iff.mp hn
    have hm1 : m % 2 = 1 := Nat.not_even_iff.mp hm
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h.mul_left 3 |>.add_right 1

/-- Equality of input parity and output residue implies equality of the
input residues one binary digit higher. -/
lemma modEq_two_pow_succ_of_acceleratedStep_modEq {n m K : ℕ}
    (hpar : n % 2 = m % 2)
    (h : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ K]) :
    n ≡ m [MOD 2 ^ (K + 1)] := by
  have hcop23 : Nat.Coprime 2 3 := by norm_num [Nat.Coprime]
  have hcop : Nat.Coprime (2 * 2 ^ K) 3 :=
    hcop23.mul_left (hcop23.pow_left K)
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ K) 2]
  have hparEven : Even n ↔ Even m := by
    simp only [Nat.even_iff, hpar]
  by_cases hn : Even n
  · have hm : Even m := hparEven.mp hn
    have h' := h.mul_left' 2
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even hn,
      Nat.two_mul_div_two_of_even hm] using h'
  · have hm : ¬Even m := fun hme => hn (hparEven.mpr hme)
    have hn1 : n % 2 = 1 := Nat.not_even_iff.mp hn
    have hm1 : m % 2 = 1 := Nat.not_even_iff.mp hm
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    have h' := h.mul_left' 2
    have h3 : 3 * n + 1 ≡ 3 * m + 1 [MOD 2 * 2 ^ K] := by
      simpa [acceleratedStep, hn, hm,
        Nat.two_mul_div_two_of_even hnEven,
        Nat.two_mul_div_two_of_even hmEven] using h'
    exact Nat.ModEq.cancel_left_of_coprime hcop
      (Nat.ModEq.add_right_cancel' 1 h3)

/-- The output residue modulo `2^K` depends only on the input residue modulo
`2^(K+1)`.  This holds for every `K`, hence in particular for `K ≥ 1`. -/
theorem acceleratedStep_mod_of_modEq {K n m : ℕ}
    (h : n ≡ m [MOD 2 ^ (K + 1)]) :
    acceleratedStep n % 2 ^ K = acceleratedStep m % 2 ^ K := by
  apply acceleratedStep_modEq_of_modEq_two_mul
  simpa [Nat.pow_succ, Nat.mul_comm] using h

theorem acceleratedStep_mod_reduce (K n : ℕ) :
    acceleratedStep (n % 2 ^ (K + 1)) % 2 ^ K =
      acceleratedStep n % 2 ^ K :=
  acceleratedStep_mod_of_modEq (Nat.mod_modEq n (2 ^ (K + 1)))

/-- Parity-separated uniqueness on the canonical finite representatives. -/
lemma preimage_unique_of_even {K : ℕ} {x : Fin (2 ^ (K + 1))}
    {r : Fin (2 ^ K)} (hxEven : Even x.val)
    (hx : acceleratedStep x.val % 2 ^ K = r.val) :
    x = evenPreimage K r := by
  apply Fin.ext
  have hpar : x.val % 2 = (evenPreimage K r).val % 2 := by
    rw [Nat.even_iff.mp hxEven, Nat.even_iff.mp (evenPreimage_even K r)]
  have hstep : acceleratedStep x.val ≡
      acceleratedStep (evenPreimage K r).val [MOD 2 ^ K] :=
    hx.trans (evenPreimage_mod K r).symm
  exact (modEq_two_pow_succ_of_acceleratedStep_modEq hpar hstep).eq_of_lt_of_lt
    x.isLt (evenPreimage K r).isLt

lemma preimage_unique_of_odd {K : ℕ} {x : Fin (2 ^ (K + 1))}
    {r : Fin (2 ^ K)} (hxOdd : Odd x.val)
    (hx : acceleratedStep x.val % 2 ^ K = r.val) :
    x = oddPreimage K r := by
  apply Fin.ext
  have hpar : x.val % 2 = (oddPreimage K r).val % 2 := by
    rw [Nat.odd_iff.mp hxOdd, Nat.odd_iff.mp (oddPreimage_odd K r)]
  have hstep : acceleratedStep x.val ≡
      acceleratedStep (oddPreimage K r).val [MOD 2 ^ K] :=
    hx.trans (oddPreimage_mod K r).symm
  exact (modEq_two_pow_succ_of_acceleratedStep_modEq hpar hstep).eq_of_lt_of_lt
    x.isLt (oddPreimage K r).isLt

theorem exists_unique_even_preimage (K : ℕ) (r : Fin (2 ^ K)) :
    ∃! x : Fin (2 ^ (K + 1)),
      Even x.val ∧ acceleratedStep x.val % 2 ^ K = r.val := by
  refine ⟨evenPreimage K r,
    ⟨evenPreimage_even K r, evenPreimage_mod K r⟩, ?_⟩
  intro y hy
  exact preimage_unique_of_even hy.1 hy.2

theorem exists_unique_odd_preimage (K : ℕ) (r : Fin (2 ^ K)) :
    ∃! x : Fin (2 ^ (K + 1)),
      Odd x.val ∧ acceleratedStep x.val % 2 ^ K = r.val := by
  refine ⟨oddPreimage K r,
    ⟨oddPreimage_odd K r, oddPreimage_mod K r⟩, ?_⟩
  intro y hy
  exact preimage_unique_of_odd hy.1 hy.2

theorem preimage_eq_even_or_odd {K : ℕ} {r : Fin (2 ^ K)}
    (x : Fin (2 ^ (K + 1)))
    (hx : acceleratedStep x.val % 2 ^ K = r.val) :
    x = evenPreimage K r ∨ x = oddPreimage K r := by
  rcases Nat.even_or_odd x.val with he | ho
  · exact Or.inl (preimage_unique_of_even he hx)
  · exact Or.inr (preimage_unique_of_odd ho hx)

/-- Exhaustive two-element fibre formula; the two displayed elements are
distinct by `evenPreimage_ne_oddPreimage`. -/
theorem preimage_iff {K : ℕ} {r : Fin (2 ^ K)}
    (x : Fin (2 ^ (K + 1))) :
    acceleratedStep x.val % 2 ^ K = r.val ↔
      x = evenPreimage K r ∨ x = oddPreimage K r := by
  constructor
  · exact preimage_eq_even_or_odd x
  · rintro (rfl | rfl)
    · exact evenPreimage_mod K r
    · exact oddPreimage_mod K r

end CollatzTransferOperator
