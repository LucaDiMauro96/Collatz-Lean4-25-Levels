import Mathlib

set_option warningAsError true
set_option autoImplicit false

namespace CollatzWeightedTransfer

/-- The accelerated Terras map: an odd step is followed immediately by a halving. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The number of odd inputs among the first `k` accelerated steps. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Even (acceleratedOrbit n k) then 0 else 1

/-- Rational observables on the dyadic residue space. -/
abbrev Obs (K : ℕ) := Fin (2 ^ K) → ℚ

/-- Canonical residue representative. -/
def residue (K : ℕ) (n : ℕ) : Fin (2 ^ K) :=
  ⟨n % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩

/-- The residue observed after one accelerated step. -/
def stepResidue (K : ℕ) (n : ℕ) : Fin (2 ^ K) :=
  residue K (acceleratedStep n)

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

@[simp] theorem residue_val (K : ℕ) (n : ℕ) :
    (residue K n : ℕ) = n % 2 ^ K := rfl

@[simp] theorem stepResidue_val (K : ℕ) (n : ℕ) :
    (stepResidue K n : ℕ) = acceleratedStep n % 2 ^ K := rfl

end CollatzWeightedTransfer



namespace CollatzWeightedTransfer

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


open scoped BigOperators
open scoped Matrix

/-- Canonical reduction of a natural number to a dyadic residue is congruent
to the original number. -/
theorem residue_modEq (K n : ℕ) :
    (residue K n).val ≡ n [MOD 2 ^ K] :=
  Nat.mod_modEq n (2 ^ K)

/-- The even reduced predecessor.  This is a residue of a preimage, not the
output residue itself. -/
def eK (K : ℕ) (r : Fin (2 ^ K)) : Fin (2 ^ K) :=
  residue K (evenPreimage K r).val

/-- The odd reduced predecessor. -/
def oK (K : ℕ) (r : Fin (2 ^ K)) : Fin (2 ^ K) :=
  residue K (oddPreimage K r).val

@[simp] theorem eK_val (K : ℕ) (r : Fin (2 ^ K)) :
    (eK K r).val = (2 * r.val) % 2 ^ K := rfl

@[simp] theorem oK_val (K : ℕ) (r : Fin (2 ^ K)) :
    (oK K r).val = (oddPreimage K r).val % 2 ^ K := rfl

/-- At the one-element residue space the two reduced predecessors coincide. -/
theorem eK_zero_eq_oK (r : Fin (2 ^ 0)) : eK 0 r = oK 0 r := by
  have : Subsingleton (Fin (2 ^ 0)) := by
    simpa using (inferInstance : Subsingleton (Fin 1))
  exact Subsingleton.elim _ _

/-- At positive depth the reduced even predecessor is even. -/
theorem eK_succ_even (K : ℕ) (r : Fin (2 ^ (K + 1))) :
    Even (eK (K + 1) r).val := by
  have h : (eK (K + 1) r).val ≡ (evenPreimage (K + 1) r).val
      [MOD 2 * 2 ^ K] := by
    simpa only [eK, Nat.pow_succ, Nat.mul_comm] using
      (residue_modEq (K + 1) (evenPreimage (K + 1) r).val)
  have hp := h.of_mul_right (2 ^ K)
  rw [Nat.even_iff]
  change ((evenPreimage (K + 1) r).val % 2 ^ (K + 1)) % 2 = 0
  change ((evenPreimage (K + 1) r).val % 2 ^ (K + 1)) % 2 =
    (evenPreimage (K + 1) r).val % 2 at hp
  exact hp.trans (Nat.even_iff.mp (evenPreimage_even (K + 1) r))

/-- At positive depth the reduced odd predecessor is odd. -/
theorem oK_succ_odd (K : ℕ) (r : Fin (2 ^ (K + 1))) :
    Odd (oK (K + 1) r).val := by
  have h : (oK (K + 1) r).val ≡ (oddPreimage (K + 1) r).val
      [MOD 2 * 2 ^ K] := by
    simpa only [oK, Nat.pow_succ, Nat.mul_comm] using
      (residue_modEq (K + 1) (oddPreimage (K + 1) r).val)
  have hp := h.of_mul_right (2 ^ K)
  rw [Nat.odd_iff]
  change ((oddPreimage (K + 1) r).val % 2 ^ (K + 1)) % 2 = 1
  change ((oddPreimage (K + 1) r).val % 2 ^ (K + 1)) % 2 =
    (oddPreimage (K + 1) r).val % 2 at hp
  exact hp.trans (Nat.odd_iff.mp (oddPreimage_odd (K + 1) r))

/-- The two reduced predecessors are distinct at every positive depth. -/
theorem eK_succ_ne_oK (K : ℕ) (r : Fin (2 ^ (K + 1))) :
    eK (K + 1) r ≠ oK (K + 1) r := by
  intro h
  have he := eK_succ_even K r
  have ho := oK_succ_odd K r
  rw [h] at he
  exact (Nat.not_even_iff_odd.mpr ho) he

/-- A sparse weighted transfer row.  The odd predecessor carries weight `lambda`. -/
def weightedTransfer (K : ℕ) (lambda : ℚ) (μ : Obs K) : Obs K :=
  fun r ↦ (1 / 2 : ℚ) * (μ (eK K r) + lambda * μ (oK K r))

/-- The all-ones observable. -/
def ones (K : ℕ) : Obs K := fun _ ↦ 1

/-- Total mass of a finite rational observable. -/
def mass {K : ℕ} (μ : Obs K) : ℚ := ∑ r, μ r

@[simp] theorem ones_apply (K : ℕ) (r : Fin (2 ^ K)) : ones K r = 1 := rfl

/-- Constant observables are eigenvectors, with no positivity or nonzerodivisor
assumption on `lambda`. -/
theorem weightedTransfer_const (K : ℕ) (lambda c : ℚ) :
    weightedTransfer K lambda (fun _ ↦ c) = fun _ ↦ ((1 + lambda) / 2) * c := by
  funext r
  simp only [weightedTransfer]
  ring

/-- The eigenvalue associated with the all-ones vector is visible directly. -/
theorem weightedTransfer_ones (K : ℕ) (lambda : ℚ) :
    weightedTransfer K lambda (ones K) = ((1 + lambda) / 2) • ones K := by
  funext r
  simp only [weightedTransfer, ones_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The sparse weighted action is linear under scalar multiplication. -/
theorem weightedTransfer_smul (K : ℕ) (lambda c : ℚ) (μ : Obs K) :
    weightedTransfer K lambda (c • μ) = c • weightedTransfer K lambda μ := by
  funext r
  simp only [weightedTransfer, Pi.smul_apply, smul_eq_mul]
  ring

/-- Additivity of the sparse weighted action. -/
theorem weightedTransfer_add (K : ℕ) (lambda : ℚ) (μ ν : Obs K) :
    weightedTransfer K lambda (μ + ν) = weightedTransfer K lambda μ + weightedTransfer K lambda ν := by
  funext r
  simp only [weightedTransfer, Pi.add_apply]
  ring

@[simp] theorem weightedTransfer_zero (K : ℕ) (lambda : ℚ) :
    weightedTransfer K lambda 0 = 0 := by
  funext r
  simp [weightedTransfer]

/-- Finite-sum compatibility, useful for basis and binary-path decompositions. -/
theorem weightedTransfer_sum {ι : Type*} (K : ℕ) (lambda : ℚ)
    (s : Finset ι) (f : ι → Obs K) :
    weightedTransfer K lambda (∑ i ∈ s, f i) =
      ∑ i ∈ s, weightedTransfer K lambda (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, weightedTransfer_zero]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, weightedTransfer_add, ih]

/-- Every observable is the finite sum of its `Pi.single` components. -/
theorem obs_eq_sum_single {K : ℕ} (μ : Obs K) :
    μ = ∑ x, Pi.single x (μ x) := by
  ext r
  simp

/-- Exact expansion of a transfer application through the finite basis. -/
theorem weightedTransfer_eq_sum_single (K : ℕ) (lambda : ℚ) (μ : Obs K) :
    weightedTransfer K lambda μ =
      ∑ x, weightedTransfer K lambda (Pi.single x (μ x)) := by
  calc
    weightedTransfer K lambda μ =
        weightedTransfer K lambda (∑ x, Pi.single x (μ x)) :=
      congrArg (weightedTransfer K lambda) (obs_eq_sum_single μ)
    _ = ∑ x, weightedTransfer K lambda (Pi.single x (μ x)) :=
      weightedTransfer_sum K lambda Finset.univ (fun x ↦ Pi.single x (μ x))

/-- Exact iterates from ones, including time zero. -/
theorem weightedTransfer_iterate_ones (K : ℕ) (lambda : ℚ) (k : ℕ) :
    (weightedTransfer K lambda)^[k] (ones K) = ((1 + lambda) / 2) ^ k • ones K := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, weightedTransfer_smul,
        weightedTransfer_ones, smul_smul, pow_succ]

@[simp] theorem mass_ones (K : ℕ) : mass (ones K) = (2 ^ K : ℚ) := by
  simp [mass, ones]

theorem mass_smul {K : ℕ} (c : ℚ) (μ : Obs K) :
    mass (c • μ) = c * mass μ := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- Mass from ones, without any restriction `k ≤ K`.  The desired restricted
statement follows by rewriting `2 ^ K * (a / 2) ^ k` as
`2 ^ (K - k) * a ^ k` when `k ≤ K`. -/
theorem mass_weightedTransfer_iterate_ones (K : ℕ) (lambda : ℚ) (k : ℕ) :
    mass ((weightedTransfer K lambda)^[k] (ones K)) =
      (2 ^ K : ℚ) * ((1 + lambda) / 2) ^ k := by
  rw [weightedTransfer_iterate_ones, mass_smul, mass_ones]
  ring

/-- The requested truncated-time mass form, with natural subtraction in the
exponent and all arithmetic in the mass itself carried out in `ℚ`. -/
theorem mass_weightedTransfer_iterate_ones_of_le {K k : ℕ} (h : k ≤ K) (lambda : ℚ) :
    mass ((weightedTransfer K lambda)^[k] (ones K)) =
      (2 ^ (K - k) : ℚ) * (1 + lambda) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [mass_weightedTransfer_iterate_ones]
  have hd : k + d - k = d := by omega
  rw [hd, pow_add, div_pow]
  have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h2]

/-- Sparse rational matrix of the weighted transfer. -/
def weightedMatrix (K : ℕ) (lambda : ℚ) :
    Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  fun r x ↦
    (if eK K r = x then (1 / 2 : ℚ) else 0) +
      (if oK K r = x then (lambda / 2 : ℚ) else 0)

/-- Matrix-vector action is only a repackaging of the two-term row formula. -/
theorem weightedTransfer_eq_mulVec (K : ℕ) (lambda : ℚ) (μ : Obs K) :
    weightedTransfer K lambda μ = weightedMatrix K lambda *ᵥ μ := by
  funext r
  simp only [weightedTransfer, weightedMatrix, Matrix.mulVec_apply_eq_sum,
    add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Every row has sum `(1 + lambda) / 2`, including `K = 0`. -/
theorem weightedMatrix_row_sum (K : ℕ) (lambda : ℚ) (r : Fin (2 ^ K)) :
    ∑ x, weightedMatrix K lambda r x = (1 + lambda) / 2 := by
  simp only [weightedMatrix, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- Exact action on a basis vector.  The sum of two conditionals is necessary:
at `K = 0`, and only there, the two reduced predecessors coincide. -/
theorem weightedTransfer_basis (K : ℕ) (lambda c : ℚ)
    (x r : Fin (2 ^ K)) :
    weightedTransfer K lambda (Pi.single x c) r =
      (if eK K r = x then c / 2 else 0) +
        (if oK K r = x then lambda * c / 2 else 0) := by
  by_cases he : eK K r = x <;> by_cases ho : oK K r = x <;>
    simp [weightedTransfer, he, ho, eq_comm] <;> ring

/-- The odd lift of zero at depth one, identified by uniqueness rather than
by evaluating a modular inverse. -/
lemma oddPreimage_one_zero :
    oddPreimage 1 (0 : Fin (2 ^ 1)) = (1 : Fin (2 ^ (1 + 1))) := by
  symm
  apply preimage_unique_of_odd
  · norm_num [Nat.odd_iff]
  · norm_num [acceleratedStep, Nat.even_iff]

/-- Concrete refutation of the false reduced-even-preimage/output identity. -/
theorem eK_not_output_identity :
    ∃ r : Fin (2 ^ 1), eK 1 r ≠ r := by
  refine ⟨1, ?_⟩
  intro h
  have hv := congrArg Fin.val h
  norm_num [eK_val] at hv

/-- Concrete refutation of the false reduced-odd-preimage/output identity. -/
theorem oK_not_output_identity :
    ∃ r : Fin (2 ^ 1), oK 1 r ≠ r := by
  refine ⟨0, ?_⟩
  intro h
  have hv := congrArg Fin.val h
  norm_num [oK_val, oddPreimage_one_zero] at hv


/-- Split one step from the beginning of an orbit prefix. -/
theorem acceleratedOrbit_succ_apply (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

@[simp] theorem acceleratedOrbit_one (n : ℕ) :
    acceleratedOrbit n 1 = acceleratedStep n := by
  simpa using acceleratedOrbit_succ n 0

/-- Time-additivity of accelerated orbit prefixes. -/
theorem acceleratedOrbit_add (n j k : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit (acceleratedOrbit n j) k := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep k j n
/-- The defining end-append recursion, retained as a named rewrite rule. -/
@[simp] theorem cycleOdds_succ (n k : ℕ) :
    cycleOdds n (k + 1) = cycleOdds n k +
      if Even (acceleratedOrbit n k) then 0 else 1 := rfl

theorem cycleOdds_succ_of_even {n k : ℕ}
    (h : Even (acceleratedOrbit n k)) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  simp [cycleOdds, h]

theorem cycleOdds_succ_of_odd {n k : ℕ}
    (h : ¬ Even (acceleratedOrbit n k)) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]

/-- The odd count splits at any prefix/suffix boundary. -/
theorem cycleOdds_add (n j k : ℕ) :
    cycleOdds n (j + k) = cycleOdds n j +
      cycleOdds (acceleratedOrbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        cycleOdds n (j + (k + 1)) = cycleOdds n (j + k) +
            (if Even (acceleratedOrbit n (j + k)) then 0 else 1) := by
          rw [Nat.add_succ, cycleOdds_succ]
        _ = cycleOdds n j + cycleOdds (acceleratedOrbit n j) k +
            (if Even (acceleratedOrbit (acceleratedOrbit n j) k) then 0 else 1) := by
          rw [ih, acceleratedOrbit_add]
        _ = cycleOdds n j + cycleOdds (acceleratedOrbit n j) (k + 1) := by
          rw [cycleOdds_succ, Nat.add_assoc]

/-- Head/tail recursion for the odd count. -/
theorem cycleOdds_succ_apply (n k : ℕ) :
    cycleOdds n (k + 1) = (if Odd n then 1 else 0) +
      cycleOdds (acceleratedStep n) k := by
  rw [Nat.add_comm k 1, cycleOdds_add, acceleratedOrbit_one]
  by_cases h : Odd n
  · have hn : ¬ Even n := Nat.not_even_iff_odd.mpr h
    simp [cycleOdds, h, hn]
  · have he : Even n := Nat.not_odd_iff_even.mp h
    simp [cycleOdds, h, he]

/-
Direction A integration fragment.  Paste inside `namespace
CollatzWeightedTransfer`, after the local Level18 preimage development, m7's
`cycleOdds_succ_apply` (Odd-head form), and m2's weighted/mass API.

This fragment does not redefine the orbit, preimages, eK/oK, weightedTransfer,
ones, mass, or their product-form mass theorem.
-/

open scoped BigOperators

/-- Tagged disjoint union of the two full preimages. -/
def parityPreimagePair {ι κ : Type*} (e o : κ → ι) (p : κ × Bool) : ι :=
  if p.2 then o p.1 else e p.1

theorem parityPreimagePair_bijective {ι κ : Type*} (q : ι → κ) (e o : κ → ι)
    (he : ∀ r, q (e r) = r) (ho : ∀ r, q (o r) = r)
    (hne : ∀ r, e r ≠ o r)
    (hcomplete : ∀ x, x = e (q x) ∨ x = o (q x)) :
    Function.Bijective (parityPreimagePair e o) := by
  constructor
  · rintro ⟨r, b⟩ ⟨s, c⟩ h
    have hrs : r = s := by
      cases b <;> cases c <;>
        simpa [parityPreimagePair, he, ho] using congrArg q h
    subst s
    cases b <;> cases c
    · rfl
    · have h' : e r = o r := by simpa [parityPreimagePair] using h
      exact (hne r h').elim
    · have h' : o r = e r := by simpa [parityPreimagePair] using h
      exact (hne r h'.symm).elim
    · rfl
  · intro x
    rcases hcomplete x with hx | hx
    · exact ⟨(q x, false), by simpa [parityPreimagePair] using hx.symm⟩
    · exact ⟨(q x, true), by simpa [parityPreimagePair] using hx.symm⟩

lemma stepResidue_evenPreimage (K : ℕ) (r : Fin (2 ^ K)) :
    stepResidue K (evenPreimage K r).val = r := by
  apply Fin.ext
  exact evenPreimage_mod K r

lemma stepResidue_oddPreimage (K : ℕ) (r : Fin (2 ^ K)) :
    stepResidue K (oddPreimage K r).val = r := by
  apply Fin.ext
  exact oddPreimage_mod K r

/-- Residue rigidity for odd counts, using m7's Odd-head cons recurrence. -/
theorem cycleOdds_eq_of_modEq {n m k : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    cycleOdds n k = cycleOdds m k := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
      have hmod : n ≡ m [MOD 2 * 2 ^ k] := by
        simpa [Nat.pow_succ, Nat.mul_comm] using h
      have hstep : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k] :=
        acceleratedStep_modEq_of_modEq_two_mul hmod
      have hpar : Odd n ↔ Odd m := by
        have hp := hmod.of_mul_right (2 ^ k)
        change n % 2 = m % 2 at hp
        simp only [Nat.odd_iff, hp]
      simp only [cycleOdds_succ_apply, ih hstep, hpar]

@[simp] theorem cycleOdds_evenPreimage (K : ℕ) (r : Fin (2 ^ K)) :
    cycleOdds (evenPreimage K r).val (K + 1) = cycleOdds r.val K := by
  have hnOdd : ¬ Odd (evenPreimage K r).val :=
    Nat.not_odd_iff_even.mpr (evenPreimage_even K r)
  rw [cycleOdds_succ_apply, if_neg hnOdd,
    acceleratedStep_evenPreimage, zero_add]

/-- The odd preimage adds exactly its initial odd input. -/
@[simp] theorem cycleOdds_oddPreimage (K : ℕ) (r : Fin (2 ^ K)) :
    cycleOdds (oddPreimage K r).val (K + 1) = cycleOdds r.val K + 1 := by
  have hmod : acceleratedStep (oddPreimage K r).val ≡ r.val [MOD 2 ^ K] := by
    change acceleratedStep (oddPreimage K r).val % 2 ^ K = r.val % 2 ^ K
    rw [oddPreimage_mod, Nat.mod_eq_of_lt r.isLt]
  rw [cycleOdds_succ_apply, if_pos (oddPreimage_odd K r),
    cycleOdds_eq_of_modEq hmod]
  omega

theorem sum_cycleOdds_pow_succ (lambda : ℚ) (K : ℕ) :
    (∑ n : Fin (2 ^ (K + 1)), lambda ^ (cycleOdds n.val (K + 1))) =
      (1 + lambda) * ∑ r : Fin (2 ^ K), lambda ^ (cycleOdds r.val K) := by
  let pair := parityPreimagePair (evenPreimage K) (oddPreimage K)
  have hpair : Function.Bijective pair := by
    apply parityPreimagePair_bijective
      (fun x : Fin (2 ^ (K + 1)) => stepResidue K x.val)
      (evenPreimage K) (oddPreimage K)
    · exact stepResidue_evenPreimage K
    · exact stepResidue_oddPreimage K
    · exact evenPreimage_ne_oddPreimage K
    · intro x
      exact preimage_eq_even_or_odd x rfl
  calc
    (∑ n : Fin (2 ^ (K + 1)), lambda ^ (cycleOdds n.val (K + 1))) =
        ∑ p : Fin (2 ^ K) × Bool, lambda ^ (cycleOdds (pair p).val (K + 1)) := by
      symm
      exact Fintype.sum_bijective pair hpair _ _ (fun _ ↦ rfl)
    _ = ∑ r : Fin (2 ^ K),
        (lambda ^ (cycleOdds r.val K) + lambda ^ (cycleOdds r.val K + 1)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r _
      rw [Fintype.sum_bool]
      simp only [pair, parityPreimagePair, Bool.false_eq_true, ↓reduceIte,
        cycleOdds_evenPreimage, cycleOdds_oddPreimage]
      ring
    _ = (1 + lambda) * ∑ r : Fin (2 ^ K), lambda ^ (cycleOdds r.val K) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [pow_succ]
      ring

/-- Exact binomial identity for every rational `lambda` and every `K`. -/
theorem sum_cycleOdds_pow (lambda : ℚ) (K : ℕ) :
    (∑ n : Fin (2 ^ K), lambda ^ (cycleOdds n.val K)) = (1 + lambda) ^ K := by
  induction K with
  | zero => simp [cycleOdds]
  | succ K ih =>
      rw [sum_cycleOdds_pow_succ, ih, pow_succ]
      ring

/-- The empty parity word gives one at `K = 0`, including `lambda = 0` and `-1`. -/
theorem sum_cycleOdds_pow_zero (lambda : ℚ) :
    (∑ n : Fin (2 ^ 0), lambda ^ (cycleOdds n.val 0)) = 1 := by
  simp [cycleOdds]

/-- Required mass formula, obtained from m2's product form and the binomial
identity.  All powers in the statement are natural powers in `ℚ`. -/
theorem mass_weightedTransfer_iterate_ones_eq_sum {K k : ℕ} (hk : k ≤ K) (lambda : ℚ) :
    mass ((weightedTransfer K lambda)^[k] (ones K)) =
      (2 ^ (K - k) : ℚ) * ∑ n : Fin (2 ^ k), lambda ^ (cycleOdds n.val k) := by
  rw [mass_weightedTransfer_iterate_ones_of_le hk, sum_cycleOdds_pow]

end CollatzWeightedTransfer


open scoped BigOperators

namespace CollatzWeightedTransfer

/-- A witness used to define the least odd count that can give growth. -/
theorem growthWitness (k : ℕ) : ∃ s : ℕ, 2 ^ k ≤ 3 ^ s :=
  ⟨k, Nat.pow_le_pow_left (by omega) k⟩

/-- The least `s` satisfying `2^k ≤ 3^s`; no real logarithms are needed. -/
def minOddsForGrowth (k : ℕ) : ℕ :=
  Nat.find (growthWitness k)

lemma minOddsForGrowth_spec (k : ℕ) :
    2 ^ k ≤ 3 ^ minOddsForGrowth k :=
  Nat.find_spec (growthWitness k)

lemma minOddsForGrowth_le {k s : ℕ} (hs : 2 ^ k ≤ 3 ^ s) :
    minOddsForGrowth k ≤ s :=
  Nat.find_min' (growthWitness k) hs

lemma minOddsForGrowth_eq {k s : ℕ} (hs : 2 ^ k ≤ 3 ^ s)
    (hleast : ∀ t : ℕ, 2 ^ k ≤ 3 ^ t → s ≤ t) :
    minOddsForGrowth k = s := by
  exact le_antisymm (minOddsForGrowth_le hs) (hleast _ (minOddsForGrowth_spec k))

@[simp] lemma minOddsForGrowth_zero : minOddsForGrowth 0 = 0 := by
  exact le_antisymm (minOddsForGrowth_le (by norm_num)) (Nat.zero_le _)

/-- The residues whose odd count reaches the growth threshold. -/
def rebelResidues (oddCount : ℕ → ℕ → ℕ) (k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun n => 2 ^ k ≤ 3 ^ (oddCount n.val k)

def rebelCount (oddCount : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  (rebelResidues oddCount k).card

@[simp] lemma rebelCount_zero (oddCount : ℕ → ℕ → ℕ) : rebelCount oddCount 0 = 1 := by
  have h : (Finset.univ.filter fun n : Fin (2 ^ 0) =>
      2 ^ 0 ≤ 3 ^ (oddCount n.val 0)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro n _hn
    exact Nat.one_le_pow _ _ (by norm_num)
  unfold rebelCount rebelResidues
  rw [h]
  simp

/-- Elementary rational replacement for `5/8 < log 2 / log 3`. -/
lemma five_mul_le_eight_of_growth {k s : ℕ} (hs : 2 ^ k ≤ 3 ^ s) :
    5 * k ≤ 8 * s := by
  by_contra h
  have hlt : 8 * s < 5 * k := by omega
  have hpow : (3 ^ 5) ^ s ≤ (2 ^ 8) ^ s :=
    Nat.pow_le_pow_left (by norm_num) s
  have hpow' : 3 ^ (5 * s) ≤ 2 ^ (8 * s) := by
    simpa only [pow_mul] using hpow
  have hflat : 3 ^ (5 * s) < 2 ^ (5 * k) :=
    hpow'.trans_lt (Nat.pow_lt_pow_right (by norm_num) hlt)
  have hfifth : (3 ^ s) ^ 5 < (2 ^ k) ^ 5 := by
    rw [← pow_mul, ← pow_mul]
    simpa only [Nat.mul_comm] using hflat
  have hslt : 3 ^ s < 2 ^ k :=
    (Nat.pow_lt_pow_iff_left (by norm_num : (5 : ℕ) ≠ 0)).mp hfifth
  omega

lemma five_mul_le_eight_minOdds (k : ℕ) :
    5 * k ≤ 8 * minOddsForGrowth k :=
  five_mul_le_eight_of_growth (minOddsForGrowth_spec k)

/-- Chernoff domination, obtained directly from the parity-word binomial sum. -/
theorem rebelCount_chernoff (oddCount : ℕ → ℕ → ℕ)
    (hbin : ∀ (j : ℕ) (x : ℚ),
      (∑ n : Fin (2 ^ j), x ^ (oddCount n.val j)) = (1 + x) ^ j)
    (k : ℕ) (x : ℚ) (hx : 1 ≤ x) :
    (rebelCount oddCount k : ℚ) * x ^ (minOddsForGrowth k) ≤ (1 + x) ^ k := by
  calc
    (rebelCount oddCount k : ℚ) * x ^ (minOddsForGrowth k) =
        ∑ n ∈ rebelResidues oddCount k, x ^ (minOddsForGrowth k) := by
      simp [rebelCount]
    _ = ∑ n : Fin (2 ^ k),
        if n ∈ rebelResidues oddCount k then x ^ (minOddsForGrowth k) else 0 := by
      simp
    _ ≤ ∑ n : Fin (2 ^ k), x ^ (oddCount n.val k) := by
      apply Finset.sum_le_sum
      intro n _hn
      split_ifs with hn
      · apply pow_le_pow_right₀ hx
        apply minOddsForGrowth_le
        simpa only [rebelResidues, Finset.mem_filter, Finset.mem_univ, true_and] using hn
      · exact pow_nonneg (zero_le_one.trans hx) _
    _ = (1 + x) ^ k := hbin k x

/-- Raise Chernoff to the eighth power and use `5*k ≤ 8*m`. -/
lemma chernoff_eighth {R x : ℚ} {k m : ℕ}
    (hR : 0 ≤ R) (hx : 1 ≤ x)
    (h : R * x ^ m ≤ (1 + x) ^ k) (hkm : 5 * k ≤ 8 * m) :
    R ^ 8 * x ^ (5 * k) ≤ (1 + x) ^ (8 * k) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hpow := pow_le_pow_left₀ (mul_nonneg hR (pow_nonneg hx0 m)) h 8
  simp only [mul_pow, ← pow_mul] at hpow
  have hmono : x ^ (5 * k) ≤ x ^ (8 * m) := pow_le_pow_right₀ hx hkm
  have hmul := mul_le_mul_of_nonneg_left hmono (pow_nonneg hR 8)
  exact hmul.trans (by simpa only [Nat.mul_comm] using hpow)

/-- Extract a geometric density bound from an exact rational eighth-power certificate. -/
lemma density_le_of_eighth {R a b c : ℚ} (k : ℕ)
    (_hR : 0 ≤ R) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : R ^ 8 * a ^ (5 * k) ≤ b ^ (8 * k))
    (hcert : b ^ 8 ≤ c ^ 8 * 2 ^ 8 * a ^ 5) :
    R / (2 : ℚ) ^ k ≤ c ^ k := by
  have hcertk := pow_le_pow_left₀ (pow_nonneg hb.le 8) hcert k
  simp only [mul_pow, ← pow_mul] at hcertk
  have hupper : b ^ (8 * k) ≤ (c ^ (8 * k) * 2 ^ (8 * k)) * a ^ (5 * k) := by
    simpa only [mul_assoc] using hcertk
  have hcancel : R ^ 8 ≤ c ^ (8 * k) * 2 ^ (8 * k) := by
    refine le_of_mul_le_mul_right ?_ (pow_pos ha (5 * k))
    exact h.trans hupper
  have hpow8 : R ^ 8 ≤ (c ^ k * 2 ^ k) ^ 8 := by
    calc
      R ^ 8 ≤ c ^ (8 * k) * 2 ^ (8 * k) := hcancel
      _ = (c ^ k * 2 ^ k) ^ 8 := by
        simp only [mul_pow, ← pow_mul, Nat.mul_comm]
  have hle : R ≤ c ^ k * 2 ^ k :=
    le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0)
      (mul_nonneg (pow_nonneg hc k) (pow_nonneg (by norm_num) k)) hpow8
  exact (div_le_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 2) k)).2 hle

/-- A reusable geometric bound: one small rational certificate replaces all logarithms. -/
theorem rebelDensity_le_of_certificate (oddCount : ℕ → ℕ → ℕ)
    (hbin : ∀ (j : ℕ) (x : ℚ),
      (∑ n : Fin (2 ^ j), x ^ (oddCount n.val j)) = (1 + x) ^ j)
    {x c : ℚ} (hx : 1 ≤ x) (hc : 0 ≤ c)
    (hcert : (1 + x) ^ 8 ≤ c ^ 8 * 2 ^ 8 * x ^ 5) (k : ℕ) :
    (rebelCount oddCount k : ℚ) / (2 : ℚ) ^ k ≤ c ^ k := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hb : 0 < 1 + x := by linarith
  refine density_le_of_eighth (R := (rebelCount oddCount k : ℚ))
    (a := x) (b := 1 + x) (c := c) k (Nat.cast_nonneg _) hx0 hb hc ?_ hcert
  exact chernoff_eighth (Nat.cast_nonneg _) hx
    (rebelCount_chernoff oddCount hbin k x hx) (five_mul_le_eight_minOdds k)

/-- Concrete decay at `λ = 2`; the rate is explicit and independent of computations at `k`. -/
theorem rebelDensity_two_le (oddCount : ℕ → ℕ → ℕ)
    (hbin : ∀ (j : ℕ) (x : ℚ),
      (∑ n : Fin (2 ^ j), x ^ (oddCount n.val j)) = (1 + x) ^ j) (k : ℕ) :
    (rebelCount oddCount k : ℚ) / (2 : ℚ) ^ k ≤ (39 / 40 : ℚ) ^ k :=
  rebelDensity_le_of_certificate oddCount hbin (x := 2) (c := 39 / 40)
    (by norm_num) (by norm_num) (by norm_num) k

/-- Concrete decay at `λ = 3/2`, using the same threshold comparison. -/
theorem rebelDensity_threeHalves_le (oddCount : ℕ → ℕ → ℕ)
    (hbin : ∀ (j : ℕ) (x : ℚ),
      (∑ n : Fin (2 ^ j), x ^ (oddCount n.val j)) = (1 + x) ^ j) (k : ℕ) :
    (rebelCount oddCount k : ℚ) / (2 : ℚ) ^ k ≤ (39 / 40 : ℚ) ^ k :=
  rebelDensity_le_of_certificate oddCount hbin (x := 3 / 2) (c := 39 / 40)
    (by norm_num) (by norm_num) (by norm_num) k

/-- At `λ = 1`, this eighth-power method cannot certify any rate `c < 1`. -/
lemma lambda_one_no_small_certificate {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ¬ (1 + (1 : ℚ)) ^ 8 ≤ c ^ 8 * 2 ^ 8 * (1 : ℚ) ^ 5 := by
  intro h
  have hc : c ^ 8 < 1 := pow_lt_one₀ hc0 hc1 (n := 8) (by norm_num)
  have hmul : c ^ 8 * (2 : ℚ) ^ 8 < 1 * (2 : ℚ) ^ 8 :=
    mul_lt_mul_of_pos_right hc (by positivity)
  norm_num at h hmul
  linarith

/-- The honest non-strict bound at `λ = 1`; no binomial identity is needed. -/
theorem rebelDensity_le_one (oddCount : ℕ → ℕ → ℕ) (k : ℕ) :
    (rebelCount oddCount k : ℚ) / (2 : ℚ) ^ k ≤ 1 := by
  have hcard : rebelCount oddCount k ≤ 2 ^ k := by
    simpa [rebelCount, rebelResidues] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin (2 ^ k)))
        (fun n => 2 ^ k ≤ 3 ^ (oddCount n.val k)))
  have hcast : (rebelCount oddCount k : ℚ) ≤ (2 : ℚ) ^ k := by
    exact_mod_cast hcard
  exact (div_le_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 2) k)).2 (by simpa using hcast)

end CollatzWeightedTransfer


/- Concrete direction-B adapter.  Paste after:
   * the local orbit API defining cycleOdds;
   * A's sum_cycleOdds_pow;
   * RebelCountDecay.inc.lean and the existing threshold API. -/

namespace CollatzWeightedTransfer

/-- Number of `k`-bit residues whose odd count meets the growth threshold. -/
def RebelCount (k : ℕ) : ℕ :=
  rebelCount (fun n j => cycleOdds n j) k

@[simp] theorem RebelCount_zero : RebelCount 0 = 1 := by
  exact rebelCount_zero _

/-- The requested pointwise-domination/Chernoff estimate. -/
theorem RebelCount_chernoff (k : ℕ) (x : ℚ) (hx : 1 ≤ x) :
    (RebelCount k : ℚ) * x ^ (minOddsForGrowth k) ≤ (1 + x) ^ k := by
  exact rebelCount_chernoff (fun n j => cycleOdds n j)
    (fun j x => sum_cycleOdds_pow x j) k x hx

/-- Actual exponential-density decay certified using `λ = 2`. -/
theorem rebelDensity_two (k : ℕ) :
    (RebelCount k : ℚ) / (2 : ℚ) ^ k ≤ (39 / 40 : ℚ) ^ k := by
  exact rebelDensity_two_le (fun n j => cycleOdds n j)
    (fun j x => sum_cycleOdds_pow x j) k

/-- The independent fixed-weight certificate at `λ = 3/2`. -/
theorem rebelDensity_threeHalves (k : ℕ) :
    (RebelCount k : ℚ) / (2 : ℚ) ^ k ≤ (39 / 40 : ℚ) ^ k := by
  exact rebelDensity_threeHalves_le (fun n j => cycleOdds n j)
    (fun j x => sum_cycleOdds_pow x j) k

/-- The `λ = 1` estimate is deliberately non-strict. -/
theorem rebelDensity_one (k : ℕ) :
    (RebelCount k : ℚ) / (2 : ℚ) ^ k ≤ 1 := by
  exact rebelDensity_le_one (fun n j => cycleOdds n j) k

end CollatzWeightedTransfer


open scoped BigOperators

namespace CollatzWeightedTransfer

/-- The constant-one vector, kept separate from the transfer development. -/
def constantOne (ι : Type*) : ι → ℚ := fun _ => 1

/-- A rank-one operator with right factor `constantOne` and left factor `w`. -/
def probabilityProjection {ι : Type*} [Fintype ι] (w μ : ι → ℚ) : ι → ℚ :=
  fun _ => ∑ i, w i * μ i

lemma probabilityProjection_constantOne {ι : Type*} [Fintype ι] (w : ι → ℚ)
    (hw : ∑ i, w i = 1) :
    probabilityProjection w (constantOne ι) = constantOne ι := by
  funext r
  change (∑ i, w i * 1) = 1
  simpa using hw

lemma probabilityProjection_idempotent {ι : Type*} [Fintype ι] (w : ι → ℚ)
    (hw : ∑ i, w i = 1) (μ : ι → ℚ) :
    probabilityProjection w (probabilityProjection w μ) = probabilityProjection w μ := by
  funext r
  change (∑ i, w i * (∑ j, w j * μ j)) = ∑ j, w j * μ j
  rw [← Finset.sum_mul, hw, one_mul]

lemma probabilityProjection_eq_zero_of_weighted_sum_eq_zero {ι : Type*} [Fintype ι]
    (w μ : ι → ℚ) (hμ : ∑ i, w i * μ i = 0) :
    probabilityProjection w μ = 0 := by
  funext r
  change (∑ i, w i * μ i) = 0
  exact hμ

/-- Scalar used to normalize a transfer with right eigenvalue `(1 + lambda) / 2`. -/
def normalizedFactor (lambda : ℚ) : ℚ := 2 / (1 + lambda)

lemma normalizedFactor_pos {lambda : ℚ} (hlambda : 0 < lambda) : 0 < normalizedFactor lambda := by
  unfold normalizedFactor
  exact div_pos (by norm_num) (by linarith)

lemma normalizedFactor_lt_one_iff {lambda : ℚ} (hlambda : 0 < lambda) :
    normalizedFactor lambda < 1 ↔ 1 < lambda := by
  constructor
  · intro h
    have h' := (div_lt_one (by linarith : (0 : ℚ) < 1 + lambda)).mp h
    linarith
  · intro h
    apply (div_lt_one (by linarith : (0 : ℚ) < 1 + lambda)).mpr
    linarith

lemma one_lt_normalizedFactor_iff {lambda : ℚ} (hlambda : 0 < lambda) :
    1 < normalizedFactor lambda ↔ lambda < 1 := by
  constructor
  · intro h
    have h' := (one_lt_div (by linarith : (0 : ℚ) < 1 + lambda)).mp h
    linarith
  · intro h
    apply (one_lt_div (by linarith : (0 : ℚ) < 1 + lambda)).mpr
    linarith

lemma normalizedFactor_one : normalizedFactor 1 = 1 := by
  norm_num [normalizedFactor]

lemma normalizedFactor_three_halves : normalizedFactor (3 / 2) = 4 / 5 := by
  norm_num [normalizedFactor]

lemma normalizedFactor_two : normalizedFactor 2 = 2 / 3 := by
  norm_num [normalizedFactor]

/-- Small integer certificates for the elementary Chernoff estimates. -/
lemma chernoff_integer_certificates :
    3 ^ 3 < 2 ^ 5 ∧ 3 ^ 5 < 2 ^ (5 + 3) ∧ 5 ^ 5 < 2 ^ (10 - 3) * 3 ^ 3 := by
  norm_num

end CollatzWeightedTransfer

namespace CollatzWeightedTransfer

lemma chernoff_rate_two_certificate :
    (1 + 2 : ℚ) ^ 8 ≤ (39 / 40 : ℚ) ^ 8 * 2 ^ 8 * 2 ^ 5 := by
  norm_num

lemma chernoff_rate_threeHalves_certificate :
    (1 + 3 / 2 : ℚ) ^ 8 ≤ (39 / 40 : ℚ) ^ 8 * 2 ^ 8 * (3 / 2 : ℚ) ^ 5 := by
  norm_num

end CollatzWeightedTransfer


namespace CollatzWeightedTransfer

open scoped BigOperators

/-- The natural additive correction in the exact affine orbit equation. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if Even (acceleratedOrbit n k) then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleCorrection_succ_of_even {n k : ℕ}
    (h : Even (acceleratedOrbit n k)) :
    cycleCorrection n (k + 1) = cycleCorrection n k := by
  simp [cycleCorrection, h]

theorem cycleCorrection_succ_of_odd {n k : ℕ}
    (h : ¬ Even (acceleratedOrbit n k)) :
    cycleCorrection n (k + 1) = 3 * cycleCorrection n k + 2 ^ k := by
  simp [cycleCorrection, h]

/-- Exact doubling equation for an even accelerated step. -/
theorem two_mul_acceleratedStep_of_even {n : ℕ} (h : Even n) :
    2 * acceleratedStep n = n := by
  have hdiv : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp h)
  simp only [acceleratedStep, h, ↓reduceIte]
  exact Nat.mul_div_cancel' hdiv

/-- Exact doubling equation for an odd accelerated step. -/
theorem two_mul_acceleratedStep_of_odd {n : ℕ} (h : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  have hn : ¬ Even n := Nat.not_even_iff_odd.mpr h
  have hmod : n % 2 ≠ 0 := fun hm => hn (Nat.even_iff.mpr hm)
  have hdiv : 2 ∣ 3 * n + 1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    omega
  simp only [acceleratedStep, hn, ↓reduceIte]
  exact Nat.mul_div_cancel' hdiv

/-- The exact affine equation over the naturals. -/
theorem two_pow_mul_orbit_eq_three_pow_mul_add_correction (n : ℕ) :
    ∀ k : ℕ, 2 ^ k * acceleratedOrbit n k =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [acceleratedOrbit_succ, cycleOdds_succ_of_even h,
          cycleCorrection_succ_of_even h]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * acceleratedOrbit n k := by
            rw [two_mul_acceleratedStep_of_even h]
          _ = 3 ^ (cycleOdds n k) * n + cycleCorrection n k := ih
      · rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd h,
          cycleCorrection_succ_of_odd h]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * (3 * acceleratedOrbit n k + 1) := by
            rw [two_mul_acceleratedStep_of_odd (Nat.not_even_iff_odd.mp h)]
          _ = 3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ (cycleOdds n k) * n + cycleCorrection n k) + 2 ^ k := by
            rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
              (3 * cycleCorrection n k + 2 ^ k) := by ring

/-- There are at most `k` odd steps among the first `k` steps. -/
theorem cycleOdds_le (n : ℕ) (k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [cycleOdds_succ_of_even h]
        exact ih.trans (Nat.le_succ k)
      · rw [cycleOdds_succ_of_odd h]
        exact Nat.succ_le_succ ih

/-- Odd counts are monotone in the length of the prefix. -/
theorem cycleOdds_monotone (n : ℕ) : Monotone (cycleOdds n) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases h : Even (acceleratedOrbit n k)
  · rw [cycleOdds_succ_of_even h]
  · rw [cycleOdds_succ_of_odd h]
    omega

/-- If a prefix has no odd steps, its correction vanishes. -/
theorem cycleCorrection_eq_zero_of_cycleOdds_eq_zero {n k : ℕ}
    (hS : cycleOdds n k = 0) : cycleCorrection n k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [cycleCorrection_succ_of_even h]
        apply ih
        rw [cycleOdds_succ_of_even h] at hS
        exact hS
      · rw [cycleOdds_succ_of_odd h] at hS
        omega

/-- A prefix with an odd step has strictly positive correction. -/
theorem cycleCorrection_pos_of_cycleOdds_pos {n k : ℕ}
    (hS : 0 < cycleOdds n k) : 0 < cycleCorrection n k := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [cycleCorrection_succ_of_even h]
        apply ih
        rw [cycleOdds_succ_of_even h] at hS
        exact hS
      · rw [cycleCorrection_succ_of_odd h]
        positivity

/-- Positivity of the correction is equivalent to the presence of an odd
step. No positivity hypothesis on `n` is needed. -/
theorem cycleCorrection_pos_iff_cycleOdds_pos (n : ℕ) (k : ℕ) :
    0 < cycleCorrection n k ↔ 0 < cycleOdds n k := by
  constructor
  · intro hC
    by_contra hS
    have hS0 : cycleOdds n k = 0 := by omega
    have hC0 := cycleCorrection_eq_zero_of_cycleOdds_eq_zero hS0
    omega
  · exact cycleCorrection_pos_of_cycleOdds_pos

/-- The contribution of time `i` to a correction whose final odd count is
`S`. Here `cycleOdds n (i + 1)` counts odd steps through time `i`. -/
def correctionSummand (n S i : ℕ) : ℕ :=
  if Even (acceleratedOrbit n i) then 0
  else 3 ^ (S - cycleOdds n (i + 1)) * 2 ^ i

/-- Increasing the final odd count by one multiplies every earlier nonzero
summand by three. -/
theorem correctionSummand_add_one (n S i : ℕ)
    (hS : cycleOdds n (i + 1) ≤ S) :
    correctionSummand n (S + 1) i = 3 * correctionSummand n S i := by
  unfold correctionSummand
  split_ifs with h
  · simp
  · have hexponent : S + 1 - cycleOdds n (i + 1) =
        (S - cycleOdds n (i + 1)) + 1 := by omega
    rw [hexponent, pow_succ]
    ring

/-- Expanded correction formula in zero-based time. With `i' = i + 1`, the
nonzero term is exactly `3 ^ (S - S_i') * 2 ^ (i' - 1)`. -/
theorem cycleCorrection_eq_sum (n : ℕ) :
    ∀ k : ℕ, cycleCorrection n k =
      ∑ i ∈ Finset.range k, correctionSummand n (cycleOdds n k) i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [cycleCorrection_succ_of_even h, cycleOdds_succ_of_even h,
          Finset.sum_range_succ]
        have hlast : correctionSummand n (cycleOdds n k) k = 0 := by
          simp [correctionSummand, h]
        rw [hlast, add_zero, ih]
      · rw [cycleCorrection_succ_of_odd h, cycleOdds_succ_of_odd h,
          Finset.sum_range_succ]
        have hsum :
            (∑ i ∈ Finset.range k,
              correctionSummand n (cycleOdds n k + 1) i) =
              3 * ∑ i ∈ Finset.range k, correctionSummand n (cycleOdds n k) i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          apply correctionSummand_add_one
          apply cycleOdds_monotone n
          have hik : i < k := Finset.mem_range.mp hi
          omega
        have hlast : correctionSummand n (cycleOdds n k + 1) k = 2 ^ k := by
          simp [correctionSummand, h]
        calc
          3 * cycleCorrection n k + 2 ^ k =
              3 * (∑ i ∈ Finset.range k,
                correctionSummand n (cycleOdds n k) i) + 2 ^ k := by rw [ih]
          _ = (∑ i ∈ Finset.range k,
                correctionSummand n (cycleOdds n k + 1) i) + 2 ^ k := by rw [hsum]
          _ = (∑ i ∈ Finset.range k,
                correctionSummand n (cycleOdds n k + 1) i) +
              correctionSummand n (cycleOdds n k + 1) k := by rw [hlast]

/-- Sharp subtraction-free correction bound. -/
theorem cycleCorrection_scaled_bound (n : ℕ) (k : ℕ) :
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
      3 ^ cycleOdds n k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [cycleOdds_succ_of_even h, cycleCorrection_succ_of_even h]
        calc
          2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ (k + 1)) ≤
              2 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            nlinarith [Nat.zero_le (2 ^ cycleOdds n k * cycleCorrection n k)]
          _ ≤ 2 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 3 ^ cycleOdds n k * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring
      · rw [cycleOdds_succ_of_odd h, cycleCorrection_succ_of_odd h]
        calc
          2 ^ (cycleOdds n k + 1) *
                (3 * cycleCorrection n k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            ring
          _ ≤ 6 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 6 ih
          _ = 3 ^ (cycleOdds n k + 1) * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring

/-- Equivalent conventional form, with no subtraction on the left. -/
theorem cycleCorrection_add_two_pow_bound (n : ℕ) (k : ℕ) :
    cycleCorrection n k + 2 ^ k ≤
      3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ cycleOdds n k) _ (by positivity)
  calc
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
        3 ^ cycleOdds n k * 2 ^ k := cycleCorrection_scaled_bound n k
    _ = 2 ^ cycleOdds n k *
        (3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k)) := by
      have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      ring

/-- Requested sharp bound. Truncated subtraction is harmless: the theorem
also covers `k = 0`, `S = 0`, and `S = k`. -/
theorem cycleCorrection_bound (n : ℕ) (k : ℕ) :
    cycleCorrection n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hsub :
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
          2 ^ (k - cycleOdds n k) =
        3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) - 2 ^ k := by
    rw [Nat.sub_mul, hpow]
  rw [hsub]
  exact Nat.le_sub_of_add_le (cycleCorrection_add_two_pow_bound n k)

/-- Every odd entry is followed only by odd entries in the prefix. -/
def OddSuffix (n k : ℕ) : Prop :=
  ∀ {i j : ℕ}, i < j → j < k →
    ¬ Even (acceleratedOrbit n i) → ¬ Even (acceleratedOrbit n j)

/-- An entirely even prefix has zero odd count. -/
theorem cycleOdds_eq_zero_of_all_even (n : ℕ) {k : ℕ}
    (h : ∀ i < k, Even (acceleratedOrbit n i)) : cycleOdds n k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk : Even (acceleratedOrbit n k) := h k (Nat.lt_succ_self k)
      have hprev : cycleOdds n k = 0 :=
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
      rw [cycleOdds_succ_of_even hk, hprev]

/-- Equality in the scaled bound when all odd steps form a suffix. -/
theorem cycleCorrection_scaled_bound_eq_of_oddSuffix (n : ℕ) :
    ∀ k : ℕ, OddSuffix n k →
      2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) =
        3 ^ cycleOdds n k * 2 ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hsuffix
      by_cases h : Even (acceleratedOrbit n k)
      · have hall : ∀ i < k, Even (acceleratedOrbit n i) := by
          intro i hi
          by_contra hodd
          exact (hsuffix hi (Nat.lt_succ_self k) hodd) h
        have hS0 : cycleOdds n k = 0 := cycleOdds_eq_zero_of_all_even n hall
        have hC0 : cycleCorrection n k = 0 :=
          cycleCorrection_eq_zero_of_cycleOdds_eq_zero hS0
        rw [cycleOdds_succ_of_even h, cycleCorrection_succ_of_even h, hS0, hC0]
        simp
      · have hprev : OddSuffix n k := by
          intro i j hij hjk hodd
          exact hsuffix hij (Nat.lt_trans hjk (Nat.lt_succ_self k)) hodd
        rw [cycleOdds_succ_of_odd h, cycleCorrection_succ_of_odd h]
        calc
          2 ^ (cycleOdds n k + 1) *
                (3 * cycleCorrection n k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            ring
          _ = 6 * (3 ^ cycleOdds n k * 2 ^ k) := by rw [ih hprev]
          _ = 3 ^ (cycleOdds n k + 1) * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring

/-- Equality in the conventional bound for an even-prefix/odd-suffix word. -/
theorem cycleCorrection_add_two_pow_eq_of_oddSuffix {n k : ℕ}
    (hsuffix : OddSuffix n k) :
    cycleCorrection n k + 2 ^ k =
      3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ cycleOdds n k)
  calc
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) =
        3 ^ cycleOdds n k * 2 ^ k :=
      cycleCorrection_scaled_bound_eq_of_oddSuffix n k hsuffix
    _ = 2 ^ cycleOdds n k *
        (3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k)) := by
      rw [← hpow]
      ring

/-- The requested bound is attained whenever the odd steps are last. -/
theorem cycleCorrection_bound_eq_of_oddSuffix {n k : ℕ}
    (hsuffix : OddSuffix n k) :
    cycleCorrection n k =
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hsub :
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
          2 ^ (k - cycleOdds n k) =
        3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) - 2 ^ k := by
    rw [Nat.sub_mul, hpow]
  rw [hsub]
  exact Nat.eq_sub_of_add_eq (cycleCorrection_add_two_pow_eq_of_oddSuffix hsuffix)

end CollatzWeightedTransfer

/-! ## Integrated component: `05_OrbitWords` -/


/-!
Reusable definitions and elementary API for accelerated Collatz prefixes.

`parityWord n k` is a chronological list: its entry at zero-based position `j`
is the parity of `acceleratedOrbit n j`.  The `List.ofFn` representation gives
length, lookup and extensionality directly.  Both successor decompositions are
proved: append the last bit for end induction, and split off the first bit for
residue and tail induction.
-/

namespace CollatzWeightedTransfer


/-- One accelerated Collatz step; an odd step includes its first halving. -/
def parityBit (n : ℕ) : Bool := decide (Odd n)

/-- The infinite chronological parity vector of an accelerated orbit. -/
def parityVector (n j : ℕ) : Bool := parityBit (acceleratedOrbit n j)

/-- The first `k` orbit parities in chronological order. -/
def parityWord (n k : ℕ) : List Bool :=
  List.ofFn (fun j : Fin k => parityVector n j.val)

/-- Number of odd inputs to the first `k` accelerated steps. -/
@[simp] theorem parityVector_zero (n : ℕ) : parityVector n 0 = parityBit n := rfl

@[simp] theorem parityWord_zero (n : ℕ) : parityWord n 0 = [] := by
  simp [parityWord]

@[simp] theorem parityWord_length (n k : ℕ) : (parityWord n k).length = k := by
  simp [parityWord]

theorem parityVector_succ (n k : ℕ) :
    parityVector n (k + 1) = parityVector (acceleratedStep n) k := by
  simp [parityVector, acceleratedOrbit_succ_apply]

theorem parityVector_succ' (n k : ℕ) :
    parityVector n (k + 1) = parityBit (acceleratedStep (acceleratedOrbit n k)) := by
  simp [parityVector, acceleratedOrbit_succ]

@[simp] theorem parityBit_of_odd {n : ℕ} (h : Odd n) : parityBit n = true := by
  simp [parityBit, h]

@[simp] theorem parityBit_of_even {n : ℕ} (h : Even n) : parityBit n = false := by
  have hn : ¬Odd n := Nat.not_odd_iff_even.mpr h
  simp [parityBit, hn]

@[simp] theorem parityBit_eq_true {n : ℕ} : parityBit n = true ↔ Odd n := by
  simp [parityBit]

@[simp] theorem parityBit_eq_false {n : ℕ} : parityBit n = false ↔ Even n := by
  simp [parityBit]

theorem parityBit_eq_decide_mod (n : ℕ) : parityBit n = decide (n % 2 = 1) := by
  simp [parityBit, Nat.odd_iff]

/-- End extension by the parity of the last input. -/
theorem parityWord_succ (n k : ℕ) :
    parityWord n (k + 1) = parityWord n k ++ [parityVector n k] := by
  simpa [parityWord, List.concat_eq_append] using
    (List.ofFn_succ' (fun j : Fin (k + 1) => parityVector n j.val))

/-- Head/tail decomposition after one accelerated step. -/
theorem parityWord_succ_cons (n k : ℕ) :
    parityWord n (k + 1) = parityBit n :: parityWord (acceleratedStep n) k := by
  simp [parityWord, parityVector, List.ofFn_succ, acceleratedOrbit_succ_apply]

@[simp] theorem parityWord_get (n k : ℕ) (j : Fin (parityWord n k).length) :
    (parityWord n k).get j = parityVector n j.val := by
  rw [List.get_eq_getElem]
  simp [parityWord]

/-- Equality of words is equality of their finitely many chronological bits. -/
theorem parityWord_eq_iff (n m k : ℕ) :
    parityWord n k = parityWord m k ↔
      ∀ j : Fin k, parityVector n j.val = parityVector m j.val := by
  unfold parityWord
  rw [List.ofFn_inj]
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

/-- Time-additivity of chronological words. -/
theorem parityWord_add (n j k : ℕ) :
    parityWord n (j + k) = parityWord n j ++ parityWord (acceleratedOrbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, parityWord_succ, ih, parityWord_succ]
      have hbit : parityVector n (j + k) = parityVector (acceleratedOrbit n j) k := by
        unfold parityVector
        rw [acceleratedOrbit_add]
      rw [hbit, List.append_assoc]

/-- The odd count is exactly the number of `true` entries in the word. -/
theorem cycleOdds_eq_count_true (n k : ℕ) :
    cycleOdds n k = (parityWord n k).count true := by
  induction k with
  | zero => simp [cycleOdds, parityWord]
  | succ k ih =>
      rw [cycleOdds_succ, parityWord_succ, List.count_append]
      by_cases h : Even (acceleratedOrbit n k)
      · have hn : ¬Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr h
        simp [ih, parityVector, parityBit, h, hn]
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        simp [ih, parityVector, parityBit, h, ho]

theorem cycleOdds_add_count_false (n k : ℕ) :
    cycleOdds n k + (parityWord n k).count false = k := by
  rw [cycleOdds_eq_count_true]
  have h := List.count_true_add_count_false (parityWord n k)
  rw [parityWord_length n k] at h
  exact h

theorem count_false_parityWord (n k : ℕ) :
    (parityWord n k).count false = k - cycleOdds n k := by
  have h := cycleOdds_add_count_false n k
  omega

/-- An odd prefix step is visible exactly when the odd count is positive. -/
theorem cycleOdds_pos_iff (n k : ℕ) :
    0 < cycleOdds n k ↔ ∃ j < k, Odd (acceleratedOrbit n j) := by
  induction k with
  | zero => simp [cycleOdds]
  | succ k ih =>
      constructor
      · intro hk
        rw [cycleOdds_succ] at hk
        by_cases h : Even (acceleratedOrbit n k)
        · have hprev : 0 < cycleOdds n k := by simpa [h] using hk
          obtain ⟨j, hj, hodd⟩ := ih.mp hprev
          exact ⟨j, hj.trans (Nat.lt_succ_self k), hodd⟩
        · exact ⟨k, Nat.lt_succ_self k, Nat.not_even_iff_odd.mp h⟩
      · rintro ⟨j, hj, hodd⟩
        rw [cycleOdds_succ]
        by_cases h : Even (acceleratedOrbit n k)
        · have hne : j ≠ k := by
            intro hje
            subst j
            exact (Nat.not_even_iff_odd.mpr hodd) h
          have hjk : j < k := by omega
          have hprev : 0 < cycleOdds n k := ih.mpr ⟨j, hjk, hodd⟩
          simpa [h] using hprev
        · simp [h]

theorem true_mem_parityWord_iff (n k : ℕ) :
    true ∈ parityWord n k ↔ ∃ j < k, Odd (acceleratedOrbit n j) := by
  rw [← cycleOdds_pos_iff, cycleOdds_eq_count_true]
  exact List.count_pos_iff.symm

theorem cycleOdds_eq_zero_iff (n k : ℕ) :
    cycleOdds n k = 0 ↔ ∀ j < k, Even (acceleratedOrbit n j) := by
  constructor
  · intro h j hj
    apply Nat.not_odd_iff_even.mp
    intro hodd
    have hp : 0 < cycleOdds n k := (cycleOdds_pos_iff n k).mpr ⟨j, hj, hodd⟩
    omega
  · intro h
    by_contra hn
    have hp : 0 < cycleOdds n k := Nat.pos_of_ne_zero hn
    obtain ⟨j, hj, hodd⟩ := (cycleOdds_pos_iff n k).mp hp
    exact (Nat.not_even_iff_odd.mpr hodd) (h j hj)

/-- Exact division-free step equations for affine induction. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : Even n
  · rw [acceleratedStep_of_even h]
    obtain ⟨q, hq⟩ := h
    rw [hq]
    exact Nat.div_pos (by omega) (by norm_num)
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [acceleratedStep_of_odd ho]
    exact Nat.div_pos (by omega) (by norm_num)

theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- A return at time `k` makes every translate by `k` stationary. -/
theorem acceleratedOrbit_add_eq_of_cycle {n k : ℕ}
    (h : acceleratedOrbit n k = n) (j : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit n j := by
  rw [Nat.add_comm, acceleratedOrbit_add, h]

/-- Iterating a return gives periodicity on every arithmetic progression. -/
theorem acceleratedOrbit_add_mul_of_cycle {n k : ℕ}
    (h : acceleratedOrbit n k = n) (j q : ℕ) :
    acceleratedOrbit n (j + q * k) = acceleratedOrbit n j := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, acceleratedOrbit_add, ih,
        ← acceleratedOrbit_add, acceleratedOrbit_add_eq_of_cycle h]

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  simp [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

end CollatzWeightedTransfer

/-! ## Integrated component: `10_WordData` -/

/-!
Word-only odd counts and corrections, plus their orbit bridge.

Integration prerequisites in namespace `CollatzWeightedTransfer`:
`acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `parityVector`, `parityWord`,
`cycleOdds_eq_count_true`, `parityWord_succ`, and `parityWord_length`.
The header owns the sole Mathlib import and all options.
-/

namespace CollatzWeightedTransfer

/-- Update `(elapsed time, correction)` by one chronological Boolean bit. -/
def wordNext (tc : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (tc.1 + 1, if b = true then 3 * tc.2 + 2 ^ tc.1 else tc.2)

/-- Fold an entire chronological word from time zero and correction zero. -/
def wordData (w : List Bool) : ℕ × ℕ := w.foldl wordNext (0, 0)

/-- Odd count determined by a word alone. -/
def wordOdds (w : List Bool) : ℕ := w.count true

/-- Natural correction determined by a word alone. -/
def wordCorrection (w : List Bool) : ℕ := (wordData w).2

@[simp] theorem wordData_nil : wordData [] = (0, 0) := rfl

@[simp] theorem wordOdds_nil : wordOdds [] = 0 := rfl

@[simp] theorem wordCorrection_nil : wordCorrection [] = 0 := rfl

theorem wordData_snoc (w : List Bool) (b : Bool) :
    wordData (w ++ [b]) = wordNext (wordData w) b := by
  simp [wordData, List.foldl_append]

/-- The first fold component is elapsed time, for every initial state. -/
theorem foldl_wordNext_fst (w : List Bool) (t c : ℕ) :
    (w.foldl wordNext (t, c)).1 = t + w.length := by
  induction w generalizing t c with
  | nil => rfl
  | cons b w ih =>
      simp only [List.foldl_cons, wordNext, List.length_cons]
      rw [ih]
      omega

@[simp] theorem wordData_time (w : List Bool) : (wordData w).1 = w.length := by
  change (w.foldl wordNext (0, 0)).1 = w.length
  rw [← Nat.zero_add w.length]
  exact foldl_wordNext_fst w 0 0

theorem wordOdds_snoc (w : List Bool) (b : Bool) :
    wordOdds (w ++ [b]) = wordOdds w + if b = true then 1 else 0 := by
  cases b <;> simp [wordOdds, List.count_append]

theorem wordCorrection_snoc (w : List Bool) (b : Bool) :
    wordCorrection (w ++ [b]) =
      if b = true then 3 * wordCorrection w + 2 ^ w.length else wordCorrection w := by
  simp [wordCorrection, wordData_snoc, wordNext]

/-- The orbit odd count factors through its chronological word. -/
theorem cycleOdds_eq_wordOdds (n k : ℕ) :
    cycleOdds n k = wordOdds (parityWord n k) := by
  exact cycleOdds_eq_count_true n k

/-- The orbit correction likewise factors through its chronological word. -/
theorem cycleCorrection_eq_wordCorrection (n : ℕ) :
    ∀ k : ℕ, cycleCorrection n k = wordCorrection (parityWord n k) := by
  intro k
  induction k with
  | zero => simp [cycleCorrection, wordCorrection, wordData, parityWord]
  | succ k ih =>
      rw [parityWord_succ, wordCorrection_snoc]
      by_cases h : Even (acceleratedOrbit n k)
      · have hn : ¬Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr h
        have hb : parityVector n k = false := by
          simp [parityVector, parityBit, hn]
        simp [cycleCorrection, h, hb, ih]
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        have hb : parityVector n k = true := by
          simp [parityVector, parityBit, ho]
        simp [cycleCorrection, h, hb, ih]

/-- A shared word forces the same odd count. -/
theorem cycleOdds_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) : cycleOdds n k = cycleOdds m k := by
  rw [cycleOdds_eq_wordOdds, cycleOdds_eq_wordOdds, h]

/-- A shared word forces the same natural correction. -/
theorem cycleCorrection_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) :
    cycleCorrection n k = cycleCorrection m k := by
  rw [cycleCorrection_eq_wordCorrection, cycleCorrection_eq_wordCorrection, h]

/-- Both affine parameters are word-only data. -/
theorem cycleOdds_and_cycleCorrection_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) :
    cycleOdds n k = cycleOdds m k ∧ cycleCorrection n k = cycleCorrection m k := by
  exact ⟨cycleOdds_eq_of_parityWord_eq h, cycleCorrection_eq_of_parityWord_eq h⟩

end CollatzWeightedTransfer

/-! ## Integrated component: `20_Parity` -/

/-!
Two-adic rigidity of chronological accelerated parity words.

The proof descends congruences through an accelerated step and lifts them back
using the common input parity.  No finite enumeration or unproved existence
statement is used.
-/

namespace CollatzWeightedTransfer

/-- Congruent inputs have the same chronological parity word. -/
theorem parityWord_eq_of_modEq {n m k : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    parityWord n k = parityWord m k := by
  induction k generalizing n m with
  | zero => simp
  | succ k ih =>
      have hmod : n ≡ m [MOD 2 * 2 ^ k] := by
        simpa [Nat.pow_succ, Nat.mul_comm] using h
      have hstep : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k] :=
        acceleratedStep_modEq_of_modEq_two_mul hmod
      have htail : parityWord (acceleratedStep n) k =
          parityWord (acceleratedStep m) k := ih hstep
      have hpar : n % 2 = m % 2 := hmod.of_mul_right (2 ^ k)
      have hbit : parityBit n = parityBit m := by
        rw [parityBit_eq_decide_mod, parityBit_eq_decide_mod, hpar]
      rw [parityWord_succ_cons, parityWord_succ_cons, htail, hbit]

/-- Conversely, a shared chronological parity word forces congruence modulo
its length's power of two. -/
theorem modEq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) : n ≡ m [MOD 2 ^ k] := by
  induction k generalizing n m with
  | zero =>
      change n % 1 = m % 1
      rw [Nat.mod_one, Nat.mod_one]
  | succ k ih =>
      rw [parityWord_succ_cons, parityWord_succ_cons] at h
      have hbits := List.cons.inj h
      have htail : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k] := ih hbits.2
      have hdec : decide (n % 2 = 1) = decide (m % 2 = 1) := by
        simpa only [parityBit_eq_decide_mod] using hbits.1
      have hprop := decide_eq_decide.mp hdec
      have hn := Nat.mod_two_eq_zero_or_one n
      have hm := Nat.mod_two_eq_zero_or_one m
      have hpar : n % 2 = m % 2 := by omega
      exact modEq_two_pow_succ_of_acceleratedStep_modEq hpar htail

/-- Euler--Gauss rigidity: a complete accelerated parity word is exactly a
residue class modulo the corresponding power of two. -/
theorem parity_word_fixes_residue_mod_pow2 (n m k : ℕ) :
    parityWord n k = parityWord m k ↔ n ≡ m [MOD 2 ^ k] := by
  exact ⟨modEq_of_parityWord_eq, parityWord_eq_of_modEq⟩

/-- Remainder form of the same rigidity theorem. -/
theorem parityWord_eq_iff_mod (n m k : ℕ) :
    parityWord n k = parityWord m k ↔ n % 2 ^ k = m % 2 ^ k := by
  exact parity_word_fixes_residue_mod_pow2 n m k

/-- Two representatives of the same prescribed word lie in one residue class. -/
theorem non_descent_class_uniqueness {n m k : ℕ} {w : List Bool}
    (hn : parityWord n k = w) (hm : parityWord m k = w) :
    n ≡ m [MOD 2 ^ k] := by
  apply modEq_of_parityWord_eq
  exact hn.trans hm.symm

/-- Divisibility of the affine right-hand side is immediate from the exact
identity; it requires no non-descent or positivity hypothesis. -/
theorem two_pow_dvd_three_pow_mul_add_correction (n k : ℕ) :
    2 ^ k ∣ 3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  exact ⟨acceleratedOrbit n k, (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k).symm⟩

/-- Shared parity words determine both affine parameters. -/
theorem affine_data_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) :
    cycleOdds n k = cycleOdds m k ∧ cycleCorrection n k = cycleCorrection m k := by
  exact cycleOdds_and_cycleCorrection_eq_of_parityWord_eq h

/-- The non-descent class has at most one residue representative, and every
actual orbit in it satisfies the affine divisibility relation. -/
theorem non_descent_class_uniqueness_and_dvd {n m k : ℕ} {w : List Bool}
    (hn : parityWord n k = w) (hm : parityWord m k = w) :
    n ≡ m [MOD 2 ^ k] ∧ 2 ^ k ∣ 3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  exact ⟨non_descent_class_uniqueness hn hm, two_pow_dvd_three_pow_mul_add_correction n k⟩

end CollatzWeightedTransfer

/-!
Direction D: exact affine/residue bridge and adversarial statement audit.

Integration prerequisites in namespace `CollatzWeightedTransfer`:
`acceleratedStep`, `acceleratedOrbit`, `cycleOdds`, `cycleCorrection`,
`parityWord`, `two_pow_mul_orbit_eq_three_pow_mul_add_correction`,
`cycleCorrection_pos_of_cycleOdds_pos`, `parityWord_eq_of_modEq`, and
`affine_data_eq_of_parityWord_eq`.  `BridgeStandalone.lean` contains one
self-contained implementation of every prerequisite.

There are deliberately two different prefix predicates.  `BridgeNonincreasing`
bounds every value by the initial value; `BridgeNonDescent` is the Level 17
positive-time no-drop convention.  Neither is hidden in a typeclass.
-/

namespace CollatzWeightedTransfer

/-- Every value in the length-`k` prefix is at most the initial value.  This is
weaker than pairwise nonincrease, so results using it are stronger. -/
def BridgeNonincreasing (n k : ℕ) : Prop :=
  ∀ j : Fin (k + 1), acceleratedOrbit n j.val ≤ n

/-- Pairwise nonincrease of consecutive values through time `k`. -/
def BridgePairwiseNonincreasing (n k : ℕ) : Prop :=
  ∀ j : Fin k, acceleratedOrbit n (j.val + 1) ≤ acceleratedOrbit n j.val

/-- Pairwise nonincrease implies the weaker initial-value bound. -/
theorem bridge_nonincreasing_of_pairwise {n k : ℕ}
    (hmono : BridgePairwiseNonincreasing n k) : BridgeNonincreasing n k := by
  have hbound : ∀ i, i ≤ k → acceleratedOrbit n i ≤ n := by
    intro i
    induction i with
    | zero =>
        intro _
        exact le_rfl
    | succ i ih =>
        intro hsucc
        have hi : i < k := by omega
        have hstep : acceleratedOrbit n (i + 1) ≤ acceleratedOrbit n i :=
          hmono ⟨i, hi⟩
        exact hstep.trans (ih (by omega))
  intro j
  exact hbound j.val (Nat.le_of_lt_succ j.isLt)

/-- Level 17's no-drop convention, restricted to positive times at most `k`. -/
def BridgeNonDescent (n k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j

/-- The rebel inequality on affine data.  Time zero is rebel. -/
def BridgeRebel (k S : ℕ) : Prop := 2 ^ k ≤ 3 ^ S

/-- Rebel membership of a residue representative. -/
def BridgeRebelResidue (k : ℕ) (r : Fin (2 ^ k)) : Prop :=
  BridgeRebel k (cycleOdds r.val k)

/-- The canonical residue representative of `n` modulo `2 ^ k`. -/
def bridgeResidue (n k : ℕ) : Fin (2 ^ k) :=
  ⟨n % 2 ^ k, Nat.mod_lt _ (by positivity)⟩

/-- Natural-subtraction lower bound for an affine no-drop inequality.  No
order hypothesis on `p` and `q` is needed because truncation is intended. -/
theorem bridge_affine_tsub_mul_le {p q n c : ℕ}
    (h : p * n ≤ q * n + c) : (p - q) * n ≤ c := by
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  simpa [Nat.add_comm] using h

/-- In the nonnegative-gap regime, a strict endpoint drop is exactly the
strict correction bound.  This is an equivalence, not a vague smallness
condition. -/
theorem bridge_affine_lt_iff {p q n x c : ℕ} (hp : 0 < p) (hqp : q ≤ p)
    (haff : p * x = q * n + c) : x < n ↔ c < (p - q) * n := by
  have hsub : (p - q) * n + q * n = p * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hqp]
  constructor
  · intro hx
    have hlt : p * x < p * n := (Nat.mul_lt_mul_left hp).2 hx
    rw [haff] at hlt
    omega
  · intro hc
    apply (Nat.mul_lt_mul_left hp).1
    rw [haff]
    omega

/-- Non-strict affine no-drop form, with the same explicit correction. -/
theorem bridge_affine_le_iff {p q n x c : ℕ} (hp : 0 < p) (hqp : q ≤ p)
    (haff : p * x = q * n + c) : n ≤ x ↔ (p - q) * n ≤ c := by
  simpa only [not_lt] using not_congr (bridge_affine_lt_iff hp hqp haff)

/-- An endpoint bounded above by `n` gives the opposite correction bound. -/
theorem bridge_affine_upper_tsub {p q n x c : ℕ} (hqp : q ≤ p)
    (haff : p * x = q * n + c) (hxn : x ≤ n) : c ≤ (p - q) * n := by
  have hsub : (p - q) * n + q * n = p * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hqp]
  have hle : p * x ≤ p * n := Nat.mul_le_mul_left p hxn
  rw [haff] at hle
  omega

/-- Integer form of the exact strict equivalence.  It needs no gap hypothesis
and hence makes the sign of `p-q` visible instead of truncating it. -/
theorem bridge_affine_int_lt_iff {p q n x c : ℕ} (hp : 0 < p)
    (haff : p * x = q * n + c) :
    x < n ↔ (c : ℤ) < ((p : ℤ) - (q : ℤ)) * (n : ℤ) := by
  have haffZ : (p : ℤ) * (x : ℤ) = (q : ℤ) * (n : ℤ) + (c : ℤ) := by
    exact_mod_cast haff
  have hid : ((p : ℤ) - (q : ℤ)) * (n : ℤ) =
      (p : ℤ) * (n : ℤ) - (q : ℤ) * (n : ℤ) := by ring
  constructor
  · intro hx
    have hmul : p * x < p * n := (Nat.mul_lt_mul_left hp).2 hx
    have hmulZ : (p : ℤ) * (x : ℤ) < (p : ℤ) * (n : ℤ) := by
      exact_mod_cast hmul
    rw [hid]
    linarith
  · intro hc
    have hmulZ : (p : ℤ) * (x : ℤ) < (p : ℤ) * (n : ℤ) := by
      rw [hid] at hc
      linarith
    have hmul : p * x < p * n := by exact_mod_cast hmulZ
    exact (Nat.mul_lt_mul_left hp).1 hmul

/-- Canonical accelerated-orbit strict equivalence over the integers. -/
theorem bridge_endpoint_lt_iff_correction_lt_int (n k : ℕ) :
    acceleratedOrbit n k < n ↔
      (cycleCorrection n k : ℤ) <
        ((2 : ℤ) ^ k - (3 : ℤ) ^ cycleOdds n k) * (n : ℤ) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (bridge_affine_int_lt_iff
      (p := 2 ^ k) (q := 3 ^ cycleOdds n k) (n := n)
      (x := acceleratedOrbit n k) (c := cycleCorrection n k)
      (by positivity) (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k))

/-- Canonical accelerated-orbit strict equivalence with natural subtraction. -/
theorem bridge_endpoint_lt_iff_correction_lt (n k : ℕ)
    (hgap : 3 ^ cycleOdds n k ≤ 2 ^ k) :
    acceleratedOrbit n k < n ↔
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n := by
  exact bridge_affine_lt_iff (by positivity) hgap
    (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)

/-- Under nonincrease, the correction is at most the explicit gap times `n`. -/
theorem bridge_correction_le_of_nonincreasing {n k : ℕ}
    (hgap : 3 ^ cycleOdds n k ≤ 2 ^ k) (hmono : BridgeNonincreasing n k) :
    cycleCorrection n k ≤ (2 ^ k - 3 ^ cycleOdds n k) * n := by
  apply bridge_affine_upper_tsub hgap
    (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  exact hmono ⟨k, Nat.lt_succ_self k⟩

/-- Under a single no-drop endpoint inequality, the correction has the exact
lower bound needed for the Level 17 non-descent bridge. -/
theorem bridge_correction_lower_bound {n k : ℕ}
    (hnd : n ≤ acceleratedOrbit n k) :
    (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  apply bridge_affine_tsub_mul_le
  calc
    2 ^ k * n ≤ 2 ^ k * acceleratedOrbit n k := Nat.mul_le_mul_left _ hnd
    _ = 3 ^ cycleOdds n k * n + cycleCorrection n k :=
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k

/-- Full-prefix Level 17 form of the explicit lower bound.  The `k=0` case is
proved separately rather than by a vacuous positive-time witness. -/
theorem bridge_correction_lower_bound_of_nonDescent {n k : ℕ}
    (hnd : BridgeNonDescent n k) :
    (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  apply bridge_correction_lower_bound
  by_cases hk : k = 0
  · subst k
    exact le_rfl
  · exact hnd k (by omega) le_rfl

/-- Positive-gap, strict correction bound: a mathematically sufficient and
necessary condition for descent at time `k`. -/
theorem bridge_descent_at_end_of_correction_lt {n k : ℕ}
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hc : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n) :
    acceleratedOrbit n k < n :=
  (bridge_endpoint_lt_iff_correction_lt n k hgap.le).2 hc

/-- The same explicit bound supplies a positive-time descent witness. -/
theorem bridge_exists_descent_of_correction_lt {n k : ℕ}
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hc : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ acceleratedOrbit n j < n := by
  have hk : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst k
    simp at hgap
  exact ⟨k, hk, le_rfl, bridge_descent_at_end_of_correction_lt hgap hc⟩

/-- Contrapositive form for the full Level 17 no-drop prefix. -/
theorem bridge_not_nonDescent_of_correction_lt {n k : ℕ}
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hc : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n) :
    ¬ BridgeNonDescent n k := by
  intro hnd
  obtain ⟨j, hj, hjk, hdrop⟩ := bridge_exists_descent_of_correction_lt hgap hc
  exact (not_lt_of_ge (hnd j hj hjk)) hdrop

/-- The positive-gap hypothesis is already strictly non-rebel. -/
theorem bridge_not_rebel_of_positive_gap {k S : ℕ} (hgap : 3 ^ S < 2 ^ k) :
    ¬ BridgeRebel k S := by
  intro hrebel
  exact (not_le_of_gt hgap) hrebel

/-- A positive-time nonincreasing prefix cannot be rebel.  The proof uses only
the endpoint bound, so it also applies to pairwise nonincreasing prefixes. -/
theorem bridge_not_rebel_of_nonincreasing {n k : ℕ} (hk : 1 ≤ k)
    (hmono : BridgeNonincreasing n k) :
    ¬ BridgeRebel k (cycleOdds n k) := by
  intro hrebel
  change 2 ^ k ≤ 3 ^ cycleOdds n k at hrebel
  have hS : 0 < cycleOdds n k := by
    by_contra h
    have hS0 : cycleOdds n k = 0 := by omega
    rw [hS0] at hrebel
    have hpow : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
    simp only [pow_zero] at hrebel
    exact (not_le_of_gt hpow) hrebel
  have hC : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hle : acceleratedOrbit n k ≤ n := hmono ⟨k, Nat.lt_succ_self k⟩
  have haff := two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  have hfalse : 2 ^ k * acceleratedOrbit n k < 2 ^ k * acceleratedOrbit n k :=
    calc
      2 ^ k * acceleratedOrbit n k ≤ 2 ^ k * n := Nat.mul_le_mul_left _ hle
      _ ≤ 3 ^ cycleOdds n k * n := Nat.mul_le_mul_right n hrebel
      _ < 3 ^ cycleOdds n k * n + cycleCorrection n k := Nat.lt_add_of_pos_right hC
      _ = 2 ^ k * acceleratedOrbit n k := haff.symm
  exact Nat.lt_irrefl _ hfalse

/-- Pairwise form of the positive-time nonincreasing exclusion. -/
theorem bridge_not_rebel_of_pairwise_nonincreasing {n k : ℕ} (hk : 1 ≤ k)
    (hmono : BridgePairwiseNonincreasing n k) :
    ¬ BridgeRebel k (cycleOdds n k) :=
  bridge_not_rebel_of_nonincreasing hk (bridge_nonincreasing_of_pairwise hmono)

/-- Requested `n ≥ 3` corollary.  The stronger parent theorem needs no lower
bound on `n`; the explicit hypothesis is retained here for API alignment. -/
theorem bridge_not_rebel_of_nonincreasing_three {n k : ℕ} (_hn : 3 ≤ n)
    (hk : 1 ≤ k) (hmono : BridgeNonincreasing n k) :
    ¬ BridgeRebel k (cycleOdds n k) :=
  bridge_not_rebel_of_nonincreasing hk hmono

/-- Time zero is genuinely rebel; excluding it would be false. -/
theorem bridge_rebel_zero (n : ℕ) : BridgeRebel 0 (cycleOdds n 0) := by
  simp [BridgeRebel]

/-- Every length-zero prefix is nonincreasing in the endpoint convention. -/
theorem bridge_nonincreasing_zero (n : ℕ) : BridgeNonincreasing n 0 := by
  intro j
  fin_cases j
  rfl

/-- Parity-word rigidity makes both affine parameters functions of the residue. -/
theorem bridge_parity_data_residue (n k : ℕ) :
    cycleOdds n k = cycleOdds (bridgeResidue n k).val k ∧
      cycleCorrection n k = cycleCorrection (bridgeResidue n k).val k := by
  have hmod : n ≡ n % 2 ^ k [MOD 2 ^ k] := by
    change n % 2 ^ k = (n % 2 ^ k) % 2 ^ k
    simp
  simpa [bridgeResidue] using
    (affine_data_eq_of_parityWord_eq (parityWord_eq_of_modEq hmod))

/-- Actual rebel membership agrees with membership of its canonical residue. -/
theorem bridge_rebel_residue_iff (n k : ℕ) :
    BridgeRebelResidue k (bridgeResidue n k) ↔ BridgeRebel k (cycleOdds n k) := by
  change 2 ^ k ≤ 3 ^ cycleOdds (bridgeResidue n k).val k ↔
    2 ^ k ≤ 3 ^ cycleOdds n k
  rw [← (bridge_parity_data_residue n k).1]

/-- Any representative of the same residue gives the same rebel membership. -/
theorem bridge_mem_rebel_residue_iff {n k : ℕ} {r : Fin (2 ^ k)}
    (hr : n % 2 ^ k = r.val) :
    BridgeRebel k (cycleOdds n k) ↔ BridgeRebelResidue k r := by
  have hres : r = bridgeResidue n k := by
    apply Fin.ext
    exact hr.symm
  subst r
  exact (bridge_rebel_residue_iff n k).symm

/-- Residue-level formulation of the sufficient correction bound.  Both `C`
and `S` belong to the residue; the threshold still depends explicitly on `n`. -/
theorem bridge_descent_at_end_of_residue_correction_lt {n k : ℕ} {r : Fin (2 ^ k)}
    (hr : n % 2 ^ k = r.val)
    (hgap : 3 ^ cycleOdds r.val k < 2 ^ k)
    (hc : cycleCorrection r.val k < (2 ^ k - 3 ^ cycleOdds r.val k) * n) :
    acceleratedOrbit n k < n := by
  have hres : r = bridgeResidue n k := by
    apply Fin.ext
    exact hr.symm
  subst r
  have hd := bridge_parity_data_residue n k
  apply bridge_descent_at_end_of_correction_lt
  · rwa [hd.1]
  · rwa [hd.1, hd.2]

/-- REFUTED: nonincrease plus the suggested positive-gap correction bound does
not imply rebel membership.  The explicit counterexample is `n=4, k=1`, with
orbit `4,2`, `S=C=0`, threshold `4`, and rebel test `2 ≤ 1`. -/
theorem bridge_overstrong_rebel_reading_refuted :
    ¬ (∀ n k : ℕ, 3 ≤ n → BridgeNonincreasing n k →
      3 ^ cycleOdds n k < 2 ^ k →
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n →
      BridgeRebel k (cycleOdds n k)) := by
  intro h
  have hmono : BridgeNonincreasing 4 1 := by
    intro j
    fin_cases j <;> norm_num [acceleratedOrbit, acceleratedStep]
  have hgap : 3 ^ cycleOdds 4 1 < 2 ^ 1 := by
    norm_num [cycleOdds, acceleratedOrbit, acceleratedStep]
  have hc : cycleCorrection 4 1 < (2 ^ 1 - 3 ^ cycleOdds 4 1) * 4 := by
    norm_num [cycleCorrection, cycleOdds, acceleratedOrbit, acceleratedStep]
  have hr := h 4 1 (by norm_num) hmono hgap hc
  have hnr : ¬ BridgeRebel 1 (cycleOdds 4 1) := by
    norm_num [BridgeRebel, cycleOdds, acceleratedOrbit, acceleratedStep]
  exact hnr hr

/-- The same counterexample refutes the statement with the stronger pairwise
nonincrease hypothesis. -/
theorem bridge_overstrong_pairwise_rebel_reading_refuted :
    ¬ (∀ n k : ℕ, 3 ≤ n → BridgePairwiseNonincreasing n k →
      3 ^ cycleOdds n k < 2 ^ k →
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n →
      BridgeRebel k (cycleOdds n k)) := by
  intro h
  have hmono : BridgePairwiseNonincreasing 4 1 := by
    intro j
    fin_cases j
    norm_num [acceleratedOrbit, acceleratedStep]
  have hgap : 3 ^ cycleOdds 4 1 < 2 ^ 1 := by
    norm_num [cycleOdds, acceleratedOrbit, acceleratedStep]
  have hc : cycleCorrection 4 1 < (2 ^ 1 - 3 ^ cycleOdds 4 1) * 4 := by
    norm_num [cycleCorrection, cycleOdds, acceleratedOrbit, acceleratedStep]
  have hr := h 4 1 (by norm_num) hmono hgap hc
  have hnr : ¬ BridgeRebel 1 (cycleOdds 4 1) := by
    norm_num [BridgeRebel, cycleOdds, acceleratedOrbit, acceleratedStep]
  exact hnr hr

/-- REFUTED: replacing the strict correction bound by `≤` does not force a
strict drop.  At `n=1, k=2`, the orbit is `1,2,1` and `C=(4-3)*1=1`. -/
theorem bridge_nonstrict_bound_not_sufficient :
    ¬ (∀ n k : ℕ, 3 ^ cycleOdds n k ≤ 2 ^ k →
      cycleCorrection n k ≤ (2 ^ k - 3 ^ cycleOdds n k) * n →
      acceleratedOrbit n k < n) := by
  intro h
  have hx := h 1 2 (by decide) (by decide)
  exact (by decide : ¬ acceleratedOrbit 1 2 < 1) hx

/-- REFUTED: an absolute small-correction assertion without the positive-gap
hypothesis is insufficient.  At `n=3, k=1`, `C=1 < 6` but the orbit grows. -/
theorem bridge_small_correction_alone_not_sufficient :
    ¬ (∀ n k : ℕ, cycleCorrection n k < 2 ^ k * n → acceleratedOrbit n k < n) := by
  intro h
  have hx := h 3 1 (by decide)
  exact (by decide : ¬ acceleratedOrbit 3 1 < 3) hx

end CollatzWeightedTransfer


namespace CollatzWeightedTransfer
/-
General basis collapse for component C.  Place after A_integration.inc.lean,
inside namespace CollatzWeightedTransfer.  This uses only the local orbit,
preimage, two-preimage bijection, and weighted-mass APIs.
-/

open scoped BigOperators

/-- `μ` depends only on its input residue modulo `p`. -/
def PeriodicMod (K p : ℕ) (μ : Obs K) : Prop :=
  ∀ r s : Fin (2 ^ K), r.val ≡ s.val [MOD p] → μ r = μ s

/-- Every observable is periodic modulo its full residue modulus. -/
theorem periodicMod_self (K : ℕ) (μ : Obs K) : PeriodicMod K (2 ^ K) μ := by
  intro r s h
  have hrs : r = s := Fin.ext (h.eq_of_lt_of_lt r.isLt s.isLt)
  rw [hrs]

/-- Transfer exactly halves the period of an observable. -/
theorem periodicMod_weightedTransfer {K j : ℕ} (hj : 0 < j) (hjK : j ≤ K)
    (lambda : ℚ) (μ : Obs K) (hμ : PeriodicMod K (2 ^ j) μ) :
    PeriodicMod K (2 ^ (j - 1)) (weightedTransfer K lambda μ) := by
  intro r s hrs
  have hpow : 2 * 2 ^ (j - 1) = 2 ^ j := by
    calc
      2 * 2 ^ (j - 1) = 2 ^ (j - 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ (j - 1 + 1) := (Nat.pow_succ 2 (j - 1)).symm
      _ = 2 ^ j := by rw [show j - 1 + 1 = j by omega]
  have hrs' : 2 * r.val ≡ 2 * s.val [MOD 2 ^ j] := by
    rw [← hpow]
    exact hrs.mul_left' 2
  have he : (evenPreimage K r).val ≡ (evenPreimage K s).val [MOD 2 ^ j] := by
    simpa only [evenPreimage_val] using hrs'
  have hrOdd := (oddPreimage_numerator_modEq K r).of_dvd
    (Nat.pow_dvd_pow 2 (show j ≤ K + 1 by omega))
  have hsOdd := (oddPreimage_numerator_modEq K s).of_dvd
    (Nat.pow_dvd_pow 2 (show j ≤ K + 1 by omega))
  have ho : (oddPreimage K r).val ≡ (oddPreimage K s).val [MOD 2 ^ j] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (show Nat.Coprime 3 (2 ^ j) from
        (by norm_num [Nat.Coprime] : Nat.Coprime 3 2).pow_right j).symm
    apply Nat.ModEq.add_right_cancel' 1
    exact hrOdd.trans (hrs'.trans hsOdd.symm)
  have hjdvd : 2 ^ j ∣ 2 ^ K := Nat.pow_dvd_pow 2 hjK
  have he' : (eK K r).val ≡ (eK K s).val [MOD 2 ^ j] :=
    ((residue_modEq K (evenPreimage K r).val).of_dvd hjdvd).trans
      (he.trans ((residue_modEq K (evenPreimage K s).val).of_dvd hjdvd).symm)
  have ho' : (oK K r).val ≡ (oK K s).val [MOD 2 ^ j] :=
    ((residue_modEq K (oddPreimage K r).val).of_dvd hjdvd).trans
      (ho.trans ((residue_modEq K (oddPreimage K s).val).of_dvd hjdvd).symm)
  simp only [weightedTransfer]
  rw [hμ _ _ he', hμ _ _ ho']

/-- After `j ≤ K` steps the output period is `2^(K-j)`. -/
theorem periodicMod_weightedTransfer_iterate {K j : ℕ} (hj : j ≤ K)
    (lambda : ℚ) (μ : Obs K) :
    PeriodicMod K (2 ^ (K - j)) ((weightedTransfer K lambda)^[j] μ) := by
  revert hj μ
  induction j with
  | zero =>
      intro hj μ
      simpa only [Nat.sub_zero, Function.iterate_zero_apply] using periodicMod_self K μ
  | succ j ih =>
      intro hj μ
      have hjk : j ≤ K := by omega
      rw [Function.iterate_succ_apply']
      have hprev := ih hjk μ
      have hpos : 0 < K - j := by omega
      have hle : K - j ≤ K := Nat.sub_le _ _
      have h := periodicMod_weightedTransfer hpos hle lambda _ hprev
      simpa only [Nat.sub_sub] using h

/-- At time `K`, every two output rows agree. -/
theorem weightedTransfer_iterate_rows_eq (K : ℕ) (lambda : ℚ) (μ : Obs K)
    (r s : Fin (2 ^ K)) :
    (weightedTransfer K lambda)^[K] μ r = (weightedTransfer K lambda)^[K] μ s := by
  have h := periodicMod_weightedTransfer_iterate (K := K) (j := K)
    (Nat.le_refl K) lambda μ r s
  apply h
  simp only [Nat.sub_self, pow_zero]
  exact Nat.modEq_one

/-- Weight attached to one full preimage, before summing its two lifts. -/
def pathWeight (K j : ℕ) (lambda : ℚ) (n : ℕ) : ℚ :=
  (if Even n then (1 / 2 : ℚ) else lambda / 2) *
    lambda ^ cycleOdds (stepResidue K n).val j

/-- The two-lift weight is half of the target word weight. -/
theorem pathWeight_of_residue {K j : ℕ} (hj : j + 1 ≤ K) (lambda : ℚ)
    (x : Fin (2 ^ K)) (n : ℕ) (hn : residue K n = x) :
    pathWeight K j lambda n = (1 / 2 : ℚ) * lambda ^ cycleOdds x.val (j + 1) := by
  have hxn : x.val ≡ n [MOD 2 ^ K] := by
    rw [← hn]
    exact residue_modEq K n
  have hnx : n ≡ x.val [MOD 2 ^ (j + 1)] :=
    hxn.symm.of_dvd (Nat.pow_dvd_pow 2 hj)
  have hcount : cycleOdds n (j + 1) = cycleOdds x.val (j + 1) :=
    cycleOdds_eq_of_modEq hnx
  have hstepMod : (stepResidue K n).val ≡ acceleratedStep n [MOD 2 ^ j] :=
    (residue_modEq K (acceleratedStep n)).of_dvd
      (Nat.pow_dvd_pow 2 (show j ≤ K by omega))
  have hstep : cycleOdds (stepResidue K n).val j = cycleOdds (acceleratedStep n) j :=
    cycleOdds_eq_of_modEq hstepMod
  by_cases he : Even n
  · have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr he
    have hS : cycleOdds x.val (j + 1) = cycleOdds (stepResidue K n).val j := by
      rw [← hcount, cycleOdds_succ_apply, if_neg hno, zero_add, hstep]
    simp only [pathWeight, he, if_true, hS]
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    have hS : cycleOdds x.val (j + 1) = cycleOdds (stepResidue K n).val j + 1 := by
      rw [← hcount, cycleOdds_succ_apply, if_pos ho, hstep]
      omega
    simp only [pathWeight, he, if_false, hS, pow_succ]
    ring

/-- Reindexing by the two full preimages gives the one-step dual sum. -/
theorem sum_pathWeight_eq_transfer (K j : ℕ) (lambda : ℚ) (μ : Obs K) :
    (∑ n : Fin (2 ^ (K + 1)),
      μ (residue K n.val) * pathWeight K j lambda n.val) =
    ∑ y : Fin (2 ^ K),
      weightedTransfer K lambda μ y * lambda ^ cycleOdds y.val j := by
  let pair := parityPreimagePair (evenPreimage K) (oddPreimage K)
  have hpair : Function.Bijective pair := by
    apply parityPreimagePair_bijective
      (fun x : Fin (2 ^ (K + 1)) => stepResidue K x.val)
      (evenPreimage K) (oddPreimage K)
    · exact stepResidue_evenPreimage K
    · exact stepResidue_oddPreimage K
    · exact evenPreimage_ne_oddPreimage K
    · intro n
      exact preimage_eq_even_or_odd n rfl
  calc
    (∑ n : Fin (2 ^ (K + 1)),
        μ (residue K n.val) * pathWeight K j lambda n.val) =
      ∑ p : Fin (2 ^ K) × Bool,
        μ (residue K (pair p).val) * pathWeight K j lambda (pair p).val := by
      symm
      exact Fintype.sum_bijective pair hpair _ _ (fun _ ↦ rfl)
    _ = ∑ y : Fin (2 ^ K), ∑ b : Bool,
        μ (residue K (pair (y, b)).val) * pathWeight K j lambda (pair (y, b)).val := by
      rw [Fintype.sum_prod_type]
    _ = ∑ y : Fin (2 ^ K),
        weightedTransfer K lambda μ y * lambda ^ cycleOdds y.val j := by
      apply Finset.sum_congr rfl
      intro y hy
      have hno : ¬ Even (oddPreimage K y).val :=
        Nat.not_even_iff_odd.mpr (oddPreimage_odd K y)
      rw [Fintype.sum_bool]
      simp only [pair, parityPreimagePair, Bool.false_eq_true, if_false, if_true,
        pathWeight, weightedTransfer, eK, oK, stepResidue_evenPreimage,
        stepResidue_oddPreimage, evenPreimage_even, hno]
      ring

/-- High-bit/low-residue equivalence for the two lifts. -/
def residueLiftEquiv (K : ℕ) : Fin 2 × Fin (2 ^ K) ≃ Fin (2 ^ (K + 1)) :=
  finProdFinEquiv.trans (finCongr (by rw [Nat.pow_succ, Nat.mul_comm]))

/-- The second inverse component is exactly the canonical residue. -/
theorem residueLiftEquiv_symm_snd (K : ℕ) (n : Fin (2 ^ (K + 1))) :
    ((residueLiftEquiv K).symm n).2 = residue K n.val := by
  apply Fin.ext
  rfl

@[simp] theorem residue_residueLiftEquiv_apply (K : ℕ)
    (b : Fin 2) (x : Fin (2 ^ K)) :
    residue K ((residueLiftEquiv K) (b, x)).val = x := by
  rw [← residueLiftEquiv_symm_snd]
  simp only [Equiv.symm_apply_apply]

/-- Reindexing by high bit and low residue evaluates the same full-preimage
sum as the next odd-count weight. -/
theorem sum_pathWeight_eq_next (K j : ℕ) (hj : j + 1 ≤ K) (lambda : ℚ) (μ : Obs K) :
    (∑ n : Fin (2 ^ (K + 1)),
      μ (residue K n.val) * pathWeight K j lambda n.val) =
    ∑ x : Fin (2 ^ K), μ x * lambda ^ cycleOdds x.val (j + 1) := by
  let liftEquiv := residueLiftEquiv K
  calc
    (∑ n : Fin (2 ^ (K + 1)),
        μ (residue K n.val) * pathWeight K j lambda n.val) =
      ∑ p : Fin 2 × Fin (2 ^ K),
        μ (residue K (liftEquiv p).val) * pathWeight K j lambda (liftEquiv p).val := by
      symm
      exact Equiv.sum_comp liftEquiv (fun n : Fin (2 ^ (K + 1)) =>
        μ (residue K n.val) * pathWeight K j lambda n.val)
    _ = ∑ b : Fin 2, ∑ x : Fin (2 ^ K),
        μ (residue K (liftEquiv (b, x)).val) * pathWeight K j lambda (liftEquiv (b, x)).val := by
      rw [Fintype.sum_prod_type]
    _ = ∑ x : Fin (2 ^ K), ∑ b : Fin 2,
        μ (residue K (liftEquiv (b, x)).val) * pathWeight K j lambda (liftEquiv (b, x)).val := by
      exact Finset.sum_comm
    _ = ∑ x : Fin (2 ^ K), μ x * lambda ^ cycleOdds x.val (j + 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Fin.sum_univ_two]
      have h0 := pathWeight_of_residue hj lambda x (liftEquiv (0, x)).val
        (residue_residueLiftEquiv_apply K 0 x)
      have h1 := pathWeight_of_residue hj lambda x (liftEquiv (1, x)).val
        (residue_residueLiftEquiv_apply K 1 x)
      simp only [liftEquiv, residue_residueLiftEquiv_apply, h0, h1]
      ring

/-- Exact dual mass formula for every observable and every `j ≤ K`. -/
theorem mass_weightedTransfer_iterate_eq_sum {K j : ℕ} (hj : j ≤ K)
    (lambda : ℚ) (μ : Obs K) :
    mass ((weightedTransfer K lambda)^[j] μ) =
      ∑ x : Fin (2 ^ K), μ x * lambda ^ cycleOdds x.val j := by
  revert hj μ
  induction j with
  | zero =>
      intro hj μ
      simp only [Function.iterate_zero_apply, mass, cycleOdds_zero, pow_zero, mul_one]
  | succ j ih =>
      intro hj μ
      rw [Function.iterate_succ_apply, ih (show j ≤ K by omega)]
      rw [← sum_pathWeight_eq_transfer]
      exact sum_pathWeight_eq_next K j (by omega) lambda μ

/-- General sparse basis collapse: at time `K`, each basis vector has constant
rows and its value is the exact weight of its length-`K` parity word. -/
theorem weightedTransfer_basis_collapse (K : ℕ) (lambda : ℚ)
    (x r : Fin (2 ^ K)) :
    (weightedTransfer K lambda)^[K] (Pi.single x (1 : ℚ)) r =
      (1 / (2 : ℚ) ^ K) * lambda ^ cycleOdds x.val K := by
  let μ : Obs K := Pi.single x (1 : ℚ)
  have hrow : (weightedTransfer K lambda)^[K] μ r =
      (weightedTransfer K lambda)^[K] μ 0 :=
    weightedTransfer_iterate_rows_eq K lambda μ r 0
  rw [hrow]
  have hmass : mass ((weightedTransfer K lambda)^[K] μ) =
      (2 ^ K : ℚ) * (weightedTransfer K lambda)^[K] μ 0 := by
    have hc (s : Fin (2 ^ K)) : (weightedTransfer K lambda)^[K] μ s =
        (weightedTransfer K lambda)^[K] μ 0 :=
      weightedTransfer_iterate_rows_eq K lambda μ s 0
    simp only [mass]
    simp_rw [hc]
    simp
  have hdual := mass_weightedTransfer_iterate_eq_sum (K := K) (j := K)
    (Nat.le_refl K) lambda μ
  have hsingle : (∑ y : Fin (2 ^ K), μ y * lambda ^ cycleOdds y.val K) =
      lambda ^ cycleOdds x.val K := by
    classical
    simp [μ, Pi.single_apply]
  rw [hsingle] at hdual
  have hscale : (2 ^ K : ℚ) * (weightedTransfer K lambda)^[K] μ 0 =
      lambda ^ cycleOdds x.val K := by
    rw [← hmass]
    exact hdual
  have hq : (2 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
  have hc : (weightedTransfer K lambda)^[K] μ 0 =
      lambda ^ cycleOdds x.val K / (2 : ℚ) ^ K := by
    apply (eq_div_iff hq).mpr
    rw [mul_comm]
    exact hscale
  rw [hc]
  ring

end CollatzWeightedTransfer

namespace CollatzWeightedTransfer
/-
Integration fragment C.  Place after `WeightedApi.inc.lean`, inside namespace
`CollatzWeightedTransfer`.  The sole import and warning options are owned by
the integration header.  No declaration in this fragment is an axiom.

The only external mathematical input is the basis-collapse certificate passed
to `weightedMatrix_pow_of_basis_collapse`; `SparseCertificates.inc.lean`
discharges it in all four requested cases.  Probability/idempotence statements
also take the exact binomial identity from component A as an explicit argument.
-/

open scoped BigOperators
open scoped Matrix

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- The left rank-one factor: the weight of the residue's length-`K` word. -/
def oddWeight (K : ℕ) (lambda : ℚ) (x : Fin (2 ^ K)) : ℚ :=
  lambda ^ cycleOdds x.val K

/-- Structural rank-one matrix `2^(-K) • ones ⊗ oddWeight`. -/
def weightedRankOneMatrix (K : ℕ) (lambda : ℚ) :
    Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  fun _ x ↦ (1 / (2 : ℚ) ^ K) * oddWeight K lambda x

/-- The normalized sparse operator. -/
def normalizedTransfer (K : ℕ) (lambda : ℚ) (μ : Obs K) : Obs K :=
  (2 / (1 + lambda)) • weightedTransfer K lambda μ

/-- Matrix form of the normalized sparse operator. -/
def normalizedMatrix (K : ℕ) (lambda : ℚ) :
    Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  (2 / (1 + lambda)) • weightedMatrix K lambda

/-- Pairing with the left rank-one factor. -/
def weightedPairing (K : ℕ) (lambda : ℚ) (μ : Obs K) : ℚ :=
  ∑ x, oddWeight K lambda x * μ x

/-- `ones ⊗ oddWeight / (1+lambda)^K`; for `lambda > 0` its rows are probabilities. -/
def weightedProjectionMatrix (K : ℕ) (lambda : ℚ) :
    Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  fun _ x ↦ oddWeight K lambda x / (1 + lambda) ^ K

/-- Iteration of sparse transfer is matrix multiplication, with no dense
expansion in the proof. -/
theorem weightedTransfer_iterate_matrix (K : ℕ) (lambda : ℚ) (m : ℕ) (μ : Obs K) :
    (weightedTransfer K lambda)^[m] μ = (weightedMatrix K lambda ^ m) *ᵥ μ := by
  induction m with
  | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, weightedTransfer_eq_mulVec]
      change (weightedMatrix K lambda) *ᵥ ((weightedMatrix K lambda ^ m) *ᵥ μ) =
        (weightedMatrix K lambda ^ (m + 1)) *ᵥ μ
      rw [pow_succ']
      exact Matrix.mulVec_mulVec (M := weightedMatrix K lambda)
        (N := weightedMatrix K lambda ^ m) (v := μ)

/-- Scalar factors pass through matrix powers. -/
theorem weightedMatrix_smul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℚ) (M : Matrix ι ι ℚ) (m : ℕ) :
    (c • M) ^ m = c ^ m • M ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [pow_succ, ih, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [mul_comm c (c ^ m)]

/-- A sparse basis certificate yields the structural rank-one factorization. -/
theorem weightedMatrix_pow_of_basis_collapse (K : ℕ) (lambda : ℚ)
    (h : ∀ x r : Fin (2 ^ K),
      (weightedTransfer K lambda)^[K] (Pi.single x (1 : ℚ)) r =
        (1 / (2 : ℚ) ^ K) * lambda ^ cycleOdds x.val K) :
    weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda := by
  apply Matrix.ext_of_mulVec_single
  intro x
  rw [← weightedTransfer_iterate_matrix]
  ext r
  rw [Matrix.mulVec_single_one]
  exact h x r

/-- Unconditional general rank-one power, using the general sparse collapse
proved in `GeneralCollapse.inc.lean`. -/
theorem weightedMatrix_power_rankOne (K : ℕ) (lambda : ℚ) :
    weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda :=
  weightedMatrix_pow_of_basis_collapse K lambda (weightedTransfer_basis_collapse K lambda)

/-- Pointwise form of the rank-one power formula. -/
theorem weightedTransfer_apply_of_matrix_pow (K : ℕ) (lambda : ℚ)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda) (μ : Obs K) :
    (weightedTransfer K lambda)^[K] μ =
      fun _ ↦ (1 / (2 : ℚ) ^ K) * weightedPairing K lambda μ := by
  rw [weightedTransfer_iterate_matrix, hpow]
  funext r
  simp only [weightedRankOneMatrix, Matrix.mulVec_apply_eq_sum,
    weightedPairing, oddWeight]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- Normalization is scalar multiplication of the matrix. -/
theorem normalizedTransfer_eq_mulVec (K : ℕ) (lambda : ℚ) (μ : Obs K) :
    normalizedTransfer K lambda μ = normalizedMatrix K lambda *ᵥ μ := by
  simp only [normalizedTransfer, normalizedMatrix, weightedTransfer_eq_mulVec,
    Matrix.smul_mulVec]

/-- Iteration of the normalized operator in matrix form. -/
theorem normalizedTransfer_iterate_matrix (K : ℕ) (lambda : ℚ) (m : ℕ) (μ : Obs K) :
    (normalizedTransfer K lambda)^[m] μ = (normalizedMatrix K lambda ^ m) *ᵥ μ := by
  induction m with
  | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, normalizedTransfer_eq_mulVec]
      change (normalizedMatrix K lambda) *ᵥ ((normalizedMatrix K lambda ^ m) *ᵥ μ) =
        (normalizedMatrix K lambda ^ (m + 1)) *ᵥ μ
      rw [pow_succ']
      exact Matrix.mulVec_mulVec (M := normalizedMatrix K lambda)
        (N := normalizedMatrix K lambda ^ m) (v := μ)

/-- At time `K`, normalization turns the rank-one power into the stated
mass/probability projection. -/
theorem normalizedMatrix_pow_of_basis_collapse (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda) :
    normalizedMatrix K lambda ^ K = weightedProjectionMatrix K lambda := by
  rw [normalizedMatrix, weightedMatrix_smul_pow, hpow]
  ext r x
  simp only [Matrix.smul_apply, smul_eq_mul, weightedRankOneMatrix,
    weightedProjectionMatrix, oddWeight]
  rw [div_pow]
  have h2 : (2 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
  have hA : (1 + lambda) ^ K ≠ 0 := pow_ne_zero _ hlambda
  field_simp [h2, hA]

/-- Operator form of the normalized time-`K` projection identity. -/
theorem normalizedTransfer_K_apply_of_basis_collapse (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda) (μ : Obs K) :
    (normalizedTransfer K lambda)^[K] μ = weightedProjectionMatrix K lambda *ᵥ μ := by
  rw [normalizedTransfer_iterate_matrix,
    normalizedMatrix_pow_of_basis_collapse K lambda hlambda hpow]

/-- Unconditional normalized matrix projection for every `K` and every
`lambda ≠ -1`. -/
theorem normalizedMatrix_power_projection (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0) :
    normalizedMatrix K lambda ^ K = weightedProjectionMatrix K lambda :=
  normalizedMatrix_pow_of_basis_collapse K lambda hlambda (weightedMatrix_power_rankOne K lambda)

/-- Unconditional normalized sparse-operator projection. -/
theorem normalizedTransfer_K_projection (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0)
    (μ : Obs K) :
    (normalizedTransfer K lambda)^[K] μ = weightedProjectionMatrix K lambda *ᵥ μ :=
  normalizedTransfer_K_apply_of_basis_collapse K lambda hlambda
    (weightedMatrix_power_rankOne K lambda) μ

/-- The pairing of the left factor with the right factor is `(1+lambda)^K`.
The hypothesis is exactly component A's binomial identity at `(K,lambda)`. -/
theorem weightedPairing_ones (K : ℕ) (lambda : ℚ)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K) :
    weightedPairing K lambda (ones K) = (1 + lambda) ^ K := by
  simpa only [weightedPairing, oddWeight, ones_apply, mul_one] using hbinomial

/-- The projection sends an observable to its constant weighted mean. -/
theorem weightedProjectionMatrix_mulVec (K : ℕ) (lambda : ℚ) (μ : Obs K) :
    weightedProjectionMatrix K lambda *ᵥ μ =
      (weightedPairing K lambda μ / (1 + lambda) ^ K) • ones K := by
  funext r
  simp only [weightedProjectionMatrix, Matrix.mulVec_apply_eq_sum,
    Pi.smul_apply, ones_apply, smul_eq_mul, mul_one, weightedPairing]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]

/-- The right factor is fixed by the projection. -/
theorem weightedProjectionMatrix_mulVec_ones (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K) :
    weightedProjectionMatrix K lambda *ᵥ ones K = ones K := by
  rw [weightedProjectionMatrix_mulVec, weightedPairing_ones K lambda hbinomial,
    div_self (pow_ne_zero K hlambda), one_smul]

/-- Idempotence, stated as the exact action on every observable. -/
theorem weightedProjectionMatrix_idempotent_action (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K)
    (μ : Obs K) :
    weightedProjectionMatrix K lambda *ᵥ (weightedProjectionMatrix K lambda *ᵥ μ) =
      weightedProjectionMatrix K lambda *ᵥ μ := by
  calc
    weightedProjectionMatrix K lambda *ᵥ (weightedProjectionMatrix K lambda *ᵥ μ) =
        weightedProjectionMatrix K lambda *ᵥ
          ((weightedPairing K lambda μ / (1 + lambda) ^ K) • ones K) := by
      exact congrArg (fun ν : Obs K => weightedProjectionMatrix K lambda *ᵥ ν)
        (weightedProjectionMatrix_mulVec K lambda μ)
    _ = (weightedPairing K lambda μ / (1 + lambda) ^ K) •
        (weightedProjectionMatrix K lambda *ᵥ ones K) := by
      exact Matrix.mulVec_smul _ _ _
    _ = (weightedPairing K lambda μ / (1 + lambda) ^ K) • ones K := by
      rw [weightedProjectionMatrix_mulVec_ones K lambda hlambda hbinomial]
    _ = weightedProjectionMatrix K lambda *ᵥ μ := by
      rw [weightedProjectionMatrix_mulVec]

/-- Every row of the projection is a probability row for positive `lambda`. -/
theorem weightedProjectionMatrix_row_sum (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K)
    (r : Fin (2 ^ K)) :
    ∑ x, weightedProjectionMatrix K lambda r x = 1 := by
  simp only [weightedProjectionMatrix, oddWeight, ← Finset.sum_div]
  rw [hbinomial, div_self (pow_ne_zero K hlambda)]

theorem weightedProjectionMatrix_entry_nonneg {K : ℕ} {lambda : ℚ}
    (hlambda : 0 < lambda) (r x : Fin (2 ^ K)) :
    0 ≤ weightedProjectionMatrix K lambda r x := by
  simp only [weightedProjectionMatrix, oddWeight]
  positivity

@[simp] theorem weightedProjectionMatrix_one_entry (K : ℕ)
    (r x : Fin (2 ^ K)) :
    weightedProjectionMatrix K 1 r x = 1 / (2 : ℚ) ^ K := by
  norm_num [weightedProjectionMatrix, oddWeight]

/-- Right eigenvector and the dominant eigenvalue of the rank-one power. -/
theorem weightedMatrix_pow_mulVec_ones (K : ℕ) (lambda : ℚ)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K) :
    weightedMatrix K lambda ^ K *ᵥ ones K = ((1 + lambda) / 2) ^ K • ones K := by
  rw [hpow]
  funext r
  simp only [weightedRankOneMatrix, Matrix.mulVec_apply_eq_sum, oddWeight,
    ones_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [← Finset.mul_sum, hbinomial, div_pow]
  ring

/-- Left eigenvector with the same eigenvalue. -/
theorem oddWeight_vecMul_weightedMatrix_pow (K : ℕ) (lambda : ℚ)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K) :
    oddWeight K lambda ᵥ* (weightedMatrix K lambda ^ K) =
      ((1 + lambda) / 2) ^ K • oddWeight K lambda := by
  rw [hpow]
  funext x
  simp only [Matrix.vecMul, dotProduct, weightedRankOneMatrix, oddWeight,
    Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul, hbinomial, div_pow]
  ring

/-- General right eigenvector, with component A's binomial identity discharged. -/
theorem weightedMatrix_power_eigen_ones (K : ℕ) (lambda : ℚ) :
    weightedMatrix K lambda ^ K *ᵥ ones K = ((1 + lambda) / 2) ^ K • ones K :=
  weightedMatrix_pow_mulVec_ones K lambda (weightedMatrix_power_rankOne K lambda)
    (sum_cycleOdds_pow lambda K)

/-- General left eigenvector, with component A's binomial identity discharged. -/
theorem oddWeight_vecMul_weightedMatrix_power (K : ℕ) (lambda : ℚ) :
    oddWeight K lambda ᵥ* (weightedMatrix K lambda ^ K) =
      ((1 + lambda) / 2) ^ K • oddWeight K lambda :=
  oddWeight_vecMul_weightedMatrix_pow K lambda (weightedMatrix_power_rankOne K lambda)
    (sum_cycleOdds_pow lambda K)

/-- Exact contraction statement: the zero-weighted-pairing subspace is killed
at time `K`.  No false global strict contraction of constant vectors is used. -/
theorem weightedProjectionMatrix_mulVec_zero_of_pairing_zero (K : ℕ) (lambda : ℚ)
    (μ : Obs K) (hμ : weightedPairing K lambda μ = 0) :
    weightedProjectionMatrix K lambda *ᵥ μ = 0 := by
  rw [weightedProjectionMatrix_mulVec, hμ]
  simp

/-- Normalized time-`K` contraction on the correct invariant subspace. -/
theorem normalizedTransfer_K_eq_zero_of_pairing_zero (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda)
    (μ : Obs K) (hμ : weightedPairing K lambda μ = 0) :
    (normalizedTransfer K lambda)^[K] μ = 0 := by
  rw [normalizedTransfer_iterate_matrix,
    normalizedMatrix_pow_of_basis_collapse K lambda hlambda hpow,
    weightedProjectionMatrix_mulVec_zero_of_pairing_zero K lambda μ hμ]

/-- Unconditional exact time-`K` contraction on the weighted-zero-mean kernel. -/
theorem normalizedTransfer_K_zero (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0)
    (μ : Obs K) (hμ : weightedPairing K lambda μ = 0) :
    (normalizedTransfer K lambda)^[K] μ = 0 :=
  normalizedTransfer_K_eq_zero_of_pairing_zero K lambda hlambda
    (weightedMatrix_power_rankOne K lambda) μ hμ

/-- Constant vectors rule out global strict contraction of the normalized map. -/
theorem normalizedTransfer_ones (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0) :
    normalizedTransfer K lambda (ones K) = ones K := by
  rw [normalizedTransfer, weightedTransfer_ones, smul_smul]
  have hc : (2 / (1 + lambda)) * ((1 + lambda) / 2) = (1 : ℚ) := by
    field_simp [hlambda]
  rw [hc, one_smul]

/-- At `lambda = 1`, normalization is the identity and the pairing is ordinary mass. -/
theorem normalizedTransfer_one_operator (K : ℕ) :
    normalizedTransfer K 1 = weightedTransfer K 1 := by
  funext μ
  norm_num [normalizedTransfer]

theorem weightedPairing_one (K : ℕ) (μ : Obs K) :
    weightedPairing K 1 μ = mass μ := by
  simp only [weightedPairing, oddWeight, one_pow, one_mul, mass]

/-- Honest `lambda = 1` statement: constants are fixed (non-strict globally), while
ordinary mass-zero vectors are killed at time `K`. -/
theorem weightedTransfer_K_one_eq_zero_of_mass_zero (K : ℕ)
    (μ : Obs K) (hμ : mass μ = 0) :
    (weightedTransfer K 1)^[K] μ = 0 := by
  have hzero : weightedPairing K 1 μ = 0 := by
    rw [weightedPairing_one, hμ]
  have h := normalizedTransfer_K_eq_zero_of_pairing_zero K 1 (by norm_num)
    (weightedMatrix_power_rankOne K 1) μ hzero
  rw [normalizedTransfer_one_operator] at h
  exact h

/-- The numerical normalization factor is contractive exactly for `lambda > 1`
within the positive range. -/
theorem normalization_factor_pos_lt_one {lambda : ℚ} (hlambda : 1 < lambda) :
    0 < 2 / (1 + lambda) ∧ 2 / (1 + lambda) < 1 := by
  have hpos : 0 < 1 + lambda := by linarith
  constructor
  · positivity
  · exact (div_lt_one hpos).mpr (by linarith)

theorem normalization_factor_gt_one {lambda : ℚ} (h0 : 0 < lambda) (h1 : lambda < 1) :
    1 < 2 / (1 + lambda) := by
  have hpos : 0 < 1 + lambda := by linarith
  exact (one_lt_div hpos).mpr (by linarith)

@[simp] theorem normalization_factor_one : 2 / (1 + (1 : ℚ)) = 1 := by
  norm_num

@[simp] theorem normalization_factor_threeHalves :
    2 / (1 + (3 / 2 : ℚ)) = 4 / 5 := by
  norm_num

@[simp] theorem normalization_factor_two : 2 / (1 + (2 : ℚ)) = 2 / 3 := by
  norm_num

end CollatzWeightedTransfer


/- Fixed spectral consequences and the additional one-half normalization.
   Append after GeneralCollapse.inc.lean and RankOne.inc.lean. -/

namespace CollatzWeightedTransfer

open scoped BigOperators
open scoped Matrix

/-- The dominant right-eigenvector identity, with every premise discharged. -/
theorem weightedMatrix_pow_mulVec_ones_general (K : ℕ) (lambda : ℚ) :
    weightedMatrix K lambda ^ K *ᵥ ones K = ((1 + lambda) / 2) ^ K • ones K :=
  weightedMatrix_pow_mulVec_ones K lambda (weightedMatrix_power_rankOne K lambda)
    (sum_cycleOdds_pow lambda K)

/-- The matching left-eigenvector identity. -/
theorem oddWeight_vecMul_weightedMatrix_pow_general (K : ℕ) (lambda : ℚ) :
    oddWeight K lambda ᵥ* (weightedMatrix K lambda ^ K) =
      ((1 + lambda) / 2) ^ K • oddWeight K lambda :=
  oddWeight_vecMul_weightedMatrix_pow K lambda (weightedMatrix_power_rankOne K lambda)
    (sum_cycleOdds_pow lambda K)

/-- The normalized time-`K` projection fixes the all-ones vector. -/
theorem normalizedTransfer_K_ones (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0) :
    (normalizedTransfer K lambda)^[K] (ones K) = ones K := by
  rw [normalizedTransfer_K_projection K lambda hlambda,
    weightedProjectionMatrix_mulVec_ones K lambda hlambda (sum_cycleOdds_pow lambda K)]

/-- Explicit eigenvalue at `K = 4`, `lambda = 3/2`. -/
theorem weightedMatrix_four_threeHalves_eigen :
    weightedMatrix 4 (3 / 2 : ℚ) ^ 4 *ᵥ ones 4 = (625 / 256 : ℚ) • ones 4 := by
  simpa only [show ((1 + (3 / 2 : ℚ)) / 2) ^ 4 = (625 / 256 : ℚ) by norm_num] using
    weightedMatrix_pow_mulVec_ones_general 4 (3 / 2 : ℚ)

/-- Explicit eigenvalue at `K = 4`, `lambda = 2`. -/
theorem weightedMatrix_four_two_eigen :
    weightedMatrix 4 (2 : ℚ) ^ 4 *ᵥ ones 4 = (81 / 16 : ℚ) • ones 4 := by
  simpa only [show ((1 + (2 : ℚ)) / 2) ^ 4 = (81 / 16 : ℚ) by norm_num] using
    weightedMatrix_pow_mulVec_ones_general 4 (2 : ℚ)

/-- Explicit eigenvalue at `K = 6`, `lambda = 3/2`. -/
theorem weightedMatrix_six_threeHalves_eigen :
    weightedMatrix 6 (3 / 2 : ℚ) ^ 6 *ᵥ ones 6 = (15625 / 4096 : ℚ) • ones 6 := by
  simpa only [show ((1 + (3 / 2 : ℚ)) / 2) ^ 6 = (15625 / 4096 : ℚ) by norm_num] using
    weightedMatrix_pow_mulVec_ones_general 6 (3 / 2 : ℚ)

/-- Explicit eigenvalue at `K = 6`, `lambda = 2`. -/
theorem weightedMatrix_six_two_eigen :
    weightedMatrix 6 (2 : ℚ) ^ 6 *ᵥ ones 6 = (729 / 64 : ℚ) • ones 6 := by
  simpa only [show ((1 + (2 : ℚ)) / 2) ^ 6 = (729 / 64 : ℚ) by norm_num] using
    weightedMatrix_pow_mulVec_ones_general 6 (2 : ℚ)

/-- Required normalized projection at `K = 4`, `lambda = 3/2`. -/
theorem normalizedTransfer_four_threeHalves_projection (μ : Obs 4) :
    (normalizedTransfer 4 (3 / 2 : ℚ))^[4] μ = weightedProjectionMatrix 4 (3 / 2 : ℚ) *ᵥ μ :=
  normalizedTransfer_K_projection 4 (3 / 2 : ℚ) (by norm_num) μ

/-- Required normalized projection at `K = 4`, `lambda = 2`. -/
theorem normalizedTransfer_four_two_projection (μ : Obs 4) :
    (normalizedTransfer 4 (2 : ℚ))^[4] μ = weightedProjectionMatrix 4 (2 : ℚ) *ᵥ μ :=
  normalizedTransfer_K_projection 4 (2 : ℚ) (by norm_num) μ

/-- Required normalized projection at `K = 6`, `lambda = 3/2`. -/
theorem normalizedTransfer_six_threeHalves_projection (μ : Obs 6) :
    (normalizedTransfer 6 (3 / 2 : ℚ))^[6] μ = weightedProjectionMatrix 6 (3 / 2 : ℚ) *ᵥ μ :=
  normalizedTransfer_K_projection 6 (3 / 2 : ℚ) (by norm_num) μ

/-- Required normalized projection at `K = 6`, `lambda = 2`. -/
theorem normalizedTransfer_six_two_projection (μ : Obs 6) :
    (normalizedTransfer 6 (2 : ℚ))^[6] μ = weightedProjectionMatrix 6 (2 : ℚ) *ᵥ μ :=
  normalizedTransfer_K_projection 6 (2 : ℚ) (by norm_num) μ

/-- Half of the normalized operator; equivalently, scalar `1/(1+lambda)` times
the original weighted transfer. -/
def contractiveTransfer (K : ℕ) (lambda : ℚ) (μ : Obs K) : Obs K :=
  (1 / 2 : ℚ) • normalizedTransfer K lambda μ

/-- Matrix form of `contractiveTransfer`. -/
def contractiveMatrix (K : ℕ) (lambda : ℚ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  (1 / 2 : ℚ) • normalizedMatrix K lambda

/-- The additional normalization is exactly scalar `1/(1+lambda)`. -/
theorem contractiveTransfer_eq_one_div_smul (K : ℕ) (lambda : ℚ) (μ : Obs K) :
    contractiveTransfer K lambda μ = (1 / (1 + lambda)) • weightedTransfer K lambda μ := by
  simp only [contractiveTransfer, normalizedTransfer, smul_smul]
  congr 1
  ring

/-- Matrix action of the additionally normalized operator. -/
theorem contractiveTransfer_eq_mulVec (K : ℕ) (lambda : ℚ) (μ : Obs K) :
    contractiveTransfer K lambda μ = contractiveMatrix K lambda *ᵥ μ := by
  simp only [contractiveTransfer, contractiveMatrix, normalizedTransfer_eq_mulVec,
    Matrix.smul_mulVec]

/-- Iterating the additional normalization in matrix form. -/
theorem contractiveTransfer_iterate_matrix (K : ℕ) (lambda : ℚ) (m : ℕ) (μ : Obs K) :
    (contractiveTransfer K lambda)^[m] μ = (contractiveMatrix K lambda ^ m) *ᵥ μ := by
  induction m with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, contractiveTransfer_eq_mulVec]
      change (contractiveMatrix K lambda) *ᵥ ((contractiveMatrix K lambda ^ m) *ᵥ μ) =
        (contractiveMatrix K lambda ^ (m + 1)) *ᵥ μ
      rw [pow_succ']
      exact Matrix.mulVec_mulVec (M := contractiveMatrix K lambda)
        (N := contractiveMatrix K lambda ^ m) (v := μ)

/-- The additionally normalized matrix power is `2^(-K)` times the projection. -/
theorem contractiveMatrix_power_projection (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0) :
    contractiveMatrix K lambda ^ K = (1 / 2 : ℚ) ^ K • weightedProjectionMatrix K lambda := by
  rw [contractiveMatrix, weightedMatrix_smul_pow, normalizedMatrix_power_projection K lambda hlambda]

/-- Operator form of the additionally normalized time-`K` projection. -/
theorem contractiveTransfer_K_projection (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0)
    (μ : Obs K) :
    (contractiveTransfer K lambda)^[K] μ =
      ((1 / 2 : ℚ) ^ K) • (weightedProjectionMatrix K lambda *ᵥ μ) := by
  rw [contractiveTransfer_iterate_matrix, contractiveMatrix_power_projection K lambda hlambda,
    Matrix.smul_mulVec]

/-- A probability-row projection is nonexpansive in the finite sup norm. -/
theorem weightedProjectionMatrix_mulVec_norm_le (K : ℕ) (lambda : ℚ)
    (hlambda : 0 < lambda) (μ : Obs K) :
    ‖weightedProjectionMatrix K lambda *ᵥ μ‖ ≤ ‖μ‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg μ)).mpr
  intro r
  calc
    ‖(weightedProjectionMatrix K lambda *ᵥ μ) r‖ ≤
        ∑ x, ‖weightedProjectionMatrix K lambda r x * μ x‖ := by
      simp only [Matrix.mulVec_apply_eq_sum]
      exact norm_sum_le _ _
    _ = ∑ x, weightedProjectionMatrix K lambda r x * ‖μ x‖ := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx : (0 : ℝ) ≤ (weightedProjectionMatrix K lambda r x : ℝ) := by
        exact_mod_cast weightedProjectionMatrix_entry_nonneg hlambda r x
      rw [norm_mul]
      change ‖(weightedProjectionMatrix K lambda r x : ℝ)‖ * ‖μ x‖ = _
      rw [Real.norm_of_nonneg hx]
    _ ≤ ∑ x, weightedProjectionMatrix K lambda r x * ‖μ‖ := by
      apply Finset.sum_le_sum
      intro x hx
      have hx : (0 : ℝ) ≤ (weightedProjectionMatrix K lambda r x : ℝ) := by
        exact_mod_cast weightedProjectionMatrix_entry_nonneg hlambda r x
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm μ x) hx
    _ = ‖μ‖ := by
      have hrow := weightedProjectionMatrix_row_sum K lambda
        (by positivity) (sum_cycleOdds_pow lambda K) r
      have hrow' : (∑ x, (weightedProjectionMatrix K lambda r x : ℝ)) = 1 := by
        exact_mod_cast hrow
      rw [← Finset.sum_mul, hrow', one_mul]

/-- The extra normalization contracts every nonzero observable at positive time `K`. -/
theorem contractiveTransfer_K_norm_lt {K : ℕ} (hK : 0 < K) (lambda : ℚ)
    (hlambda : 0 < lambda) (μ : Obs K) (hμ : μ ≠ 0) :
    ‖(contractiveTransfer K lambda)^[K] μ‖ < ‖μ‖ := by
  have hnormpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
  have hpow_lt_one : (1 / 2 : ℝ) ^ K < 1 := by
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hK)
  have hproj := weightedProjectionMatrix_mulVec_norm_le K lambda hlambda μ
  have hcast : ‖((1 / 2 : ℚ) ^ K)‖ = (1 / 2 : ℝ) ^ K := by
    change ‖(((1 / 2 : ℚ) ^ K : ℚ) : ℝ)‖ = (1 / 2 : ℝ) ^ K
    norm_num
  rw [contractiveTransfer_K_projection K lambda (by positivity) μ, norm_smul, hcast]
  calc
    (1 / 2 : ℝ) ^ K * ‖weightedProjectionMatrix K lambda *ᵥ μ‖ ≤
        (1 / 2 : ℝ) ^ K * ‖μ‖ := mul_le_mul_of_nonneg_left hproj hpow_nonneg
    _ < 1 * ‖μ‖ := mul_lt_mul_of_pos_right hpow_lt_one hnormpos
    _ = ‖μ‖ := one_mul _

end CollatzWeightedTransfer


/- Public names requested by the Level 19 specification. -/

namespace CollatzWeightedTransfer

open scoped BigOperators

/-- Exact weighted mass after `k ≤ K` iterations from the constant-one density. -/
theorem weightedTransfer_iterate_one {K k : ℕ} (hk : k ≤ K) (lambda : ℚ) :
    (∑ r : Fin (2 ^ K), ((weightedTransfer K lambda)^[k] (fun _ => 1)) r) =
      (2 ^ (K - k) : ℚ) * ∑ n : Fin (2 ^ k), lambda ^ (cycleOdds n.val k) := by
  change mass ((weightedTransfer K lambda)^[k] (ones K)) = _
  exact mass_weightedTransfer_iterate_ones_eq_sum hk lambda

/-- Exact binomial generating function of the odd-step counts. -/
theorem sum_lambda_pow_cycleOdds (lambda : ℚ) (k : ℕ) :
    (∑ n : Fin (2 ^ k), lambda ^ (cycleOdds n.val k)) = (1 + lambda) ^ k :=
  sum_cycleOdds_pow lambda k

/-- Public Chernoff/Markov bound on the exceptional residue cylinders. -/
theorem rebel_cylinder_count_bound {k : ℕ} (_hk : 1 ≤ k) (lambda : ℚ)
    (hlambda : 1 ≤ lambda) :
    (RebelCount k : ℚ) * lambda ^ (minOddsForGrowth k) ≤ (1 + lambda) ^ k :=
  RebelCount_chernoff k lambda hlambda

end CollatzWeightedTransfer


namespace CollatzWeightedTransfer
/-
Non-duplicate d7 integration fragment. Paste after m4's basic
`growthWitness`, `minOddsForGrowth`, `minOddsForGrowth_spec`,
`minOddsForGrowth_le`, and `minOddsForGrowth_zero` declarations.
Do not also paste the standalone file's duplicate basic declarations.
-/

open scoped BigOperators
open Filter Topology

theorem minOddsForGrowth_le_k (k : ℕ) : minOddsForGrowth k ≤ k :=
  minOddsForGrowth_le (Nat.pow_le_pow_left (by norm_num) k)

theorem growth_iff_minOdds_le (k j : ℕ) :
    2 ^ k ≤ 3 ^ j ↔ minOddsForGrowth k ≤ j := by
  constructor
  · exact minOddsForGrowth_le
  · intro h
    exact (minOddsForGrowth_spec k).trans (Nat.pow_le_pow_right (by norm_num) h)

/-- A one-step certificate that the least growth exponent is exactly `s + 1`. -/
theorem minOddsForGrowth_eq_succ {k s : ℕ}
    (hlo : 3 ^ s < 2 ^ k) (hhi : 2 ^ k ≤ 3 ^ (s + 1)) :
    minOddsForGrowth k = s + 1 := by
  unfold minOddsForGrowth
  apply (Nat.find_eq_iff (growthWitness k)).2
  refine ⟨hhi, ?_⟩
  intro t ht
  have hts : t ≤ s := by omega
  have hpow : 3 ^ t ≤ 3 ^ s := Nat.pow_le_pow_right (by norm_num) hts
  exact not_le_of_gt (lt_of_le_of_lt hpow hlo)

theorem minOddsForGrowth_one : minOddsForGrowth 1 = 1 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

theorem minOddsForGrowth_two : minOddsForGrowth 2 = 2 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

theorem minOddsForGrowth_three : minOddsForGrowth 3 = 2 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

theorem minOddsForGrowth_four : minOddsForGrowth 4 = 3 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

theorem minOddsForGrowth_five : minOddsForGrowth 5 = 4 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

theorem minOddsForGrowth_six : minOddsForGrowth 6 = 4 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

/-- The elementary rational-exponent comparison `5/8 < log 2 / log 3`.

For positive `k`, minimality upgrades `3^5 < 2^8` to `5*k+1 ≤ 8*S`.
The `+1` and the positive-`k` hypothesis are both necessary. -/
theorem minOddsForGrowth_linear_lower {k : ℕ} (hk : 0 < k) :
    5 * k + 1 ≤ 8 * minOddsForGrowth k := by
  by_contra hbound
  have hSk : 8 * minOddsForGrowth k ≤ 5 * k := by omega
  have h₁ : 3 ^ (8 * minOddsForGrowth k) ≤ 3 ^ (5 * k) :=
    Nat.pow_le_pow_right (by norm_num) hSk
  have h₂ : 3 ^ (5 * k) < 2 ^ (8 * k) := by
    calc
      3 ^ (5 * k) = (3 ^ 5) ^ k := pow_mul 3 5 k
      _ < (2 ^ 8) ^ k := Nat.pow_lt_pow_left (by norm_num) hk.ne'
      _ = 2 ^ (8 * k) := (pow_mul 2 8 k).symm
  have h₈ : (3 ^ minOddsForGrowth k) ^ 8 < (2 ^ k) ^ 8 := by
    calc
      (3 ^ minOddsForGrowth k) ^ 8 = 3 ^ (minOddsForGrowth k * 8) :=
        (pow_mul 3 (minOddsForGrowth k) 8).symm
      _ = 3 ^ (8 * minOddsForGrowth k) := by rw [Nat.mul_comm]
      _ ≤ 3 ^ (5 * k) := h₁
      _ < 2 ^ (8 * k) := h₂
      _ = (2 ^ k) ^ 8 := by
        simpa [Nat.mul_comm] using pow_mul 2 k 8
  have hlt : 3 ^ minOddsForGrowth k < 2 ^ k :=
    (Nat.pow_lt_pow_iff_left (by norm_num : 8 ≠ 0)).1 h₈
  exact (not_lt_of_ge (minOddsForGrowth_spec k)) hlt

/-- Number of words in a `k`-bit row whose odd count lies in `[S,k]`. -/
def binomialTail (k S : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc S k, k.choose j

@[simp] theorem binomialTail_zero_left (k : ℕ) : binomialTail k 0 = 2 ^ k := by
  unfold binomialTail
  rw [← Nat.range_succ_eq_Icc_zero]
  exact Nat.sum_range_choose k

theorem binomialTail_of_lt {k S : ℕ} (h : k < S) : binomialTail k S = 0 := by
  unfold binomialTail
  rw [Finset.Icc_eq_empty_of_lt h]
  simp

/-- Exact tail formula, parameterized by an arbitrary finite type and odd-count map.

To instantiate it to Collatz, direction A must supply precisely the two hypotheses
`hc` and `hfiber`; neither hypothesis is the desired tail formula itself. -/
theorem card_rebels_eq_binomialTail
    {α : Type*} [Fintype α] (c : α → ℕ) (k : ℕ)
    (hc : ∀ a, c a ≤ k)
    (hfiber : ∀ j, (Finset.univ.filter fun a => c a = j).card = k.choose j) :
    (Finset.univ.filter fun a => 2 ^ k ≤ 3 ^ c a).card =
      binomialTail k (minOddsForGrowth k) := by
  classical
  have hset :
      (Finset.univ.filter fun a => 2 ^ k ≤ 3 ^ c a) =
        (Finset.univ.filter fun a => c a ∈ Finset.Icc (minOddsForGrowth k) k) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · intro ha
      exact ⟨minOddsForGrowth_le ha, hc a⟩
    · rintro ⟨hlo, _hhi⟩
      exact (minOddsForGrowth_spec k).trans
        (Nat.pow_le_pow_right (by norm_num) hlo)
  unfold binomialTail
  calc
    (Finset.univ.filter fun a => 2 ^ k ≤ 3 ^ c a).card =
        (Finset.univ.filter fun a =>
          c a ∈ Finset.Icc (minOddsForGrowth k) k).card :=
      congrArg (fun s : Finset α => s.card) hset
    _ = ∑ j ∈ Finset.Icc (minOddsForGrowth k) k,
          (Finset.univ.filter fun a => c a = j).card := by
      symm
      exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ
        (Finset.Icc (minOddsForGrowth k) k) c
    _ = ∑ j ∈ Finset.Icc (minOddsForGrowth k) k, k.choose j := by
      apply Finset.sum_congr rfl
      intro j _hj
      exact hfiber j

@[simp] theorem binomialTail_certificate_zero :
    binomialTail 0 (minOddsForGrowth 0) = 1 := by
  rw [minOddsForGrowth_zero]
  decide

@[simp] theorem binomialTail_certificate_one :
    binomialTail 1 (minOddsForGrowth 1) = 1 := by
  rw [minOddsForGrowth_one]
  decide

@[simp] theorem binomialTail_certificate_two :
    binomialTail 2 (minOddsForGrowth 2) = 1 := by
  rw [minOddsForGrowth_two]
  decide

@[simp] theorem binomialTail_certificate_three :
    binomialTail 3 (minOddsForGrowth 3) = 4 := by
  rw [minOddsForGrowth_three]
  decide

@[simp] theorem binomialTail_certificate_four :
    binomialTail 4 (minOddsForGrowth 4) = 5 := by
  rw [minOddsForGrowth_four]
  decide

@[simp] theorem binomialTail_certificate_five :
    binomialTail 5 (minOddsForGrowth 5) = 6 := by
  rw [minOddsForGrowth_five]
  decide

@[simp] theorem binomialTail_certificate_six :
    binomialTail 6 (minOddsForGrowth 6) = 22 := by
  rw [minOddsForGrowth_six]
  decide

/-- Ceiling of `(5*r+1)/8`, used only at the eight residues modulo `8`. -/
def tailLift (r : ℕ) : ℕ := (5 * r + 8) / 8

/-- Geometric factor for an eight-word block. -/
def blockRatio (lambda : ℚ) : ℚ := (1 + lambda) ^ 8 / (2 ^ 8 * lambda ^ 5)

/-- The bounded factor attached to the remainder `r = k % 8`. -/
def blockPrefactor (lambda : ℚ) (r : ℕ) : ℚ :=
  (1 + lambda) ^ r / (2 ^ r * lambda ^ tailLift r)

/-- A convenient uniform bound for all eight remainder factors. -/
def blockConstant (lambda : ℚ) : ℚ :=
  ∑ r ∈ Finset.range 8, blockPrefactor lambda r

theorem blockRatio_nonneg {lambda : ℚ} (hlambda : 1 ≤ lambda) :
    0 ≤ blockRatio lambda := by
  unfold blockRatio
  positivity

theorem blockPrefactor_nonneg {lambda : ℚ} (hlambda : 1 ≤ lambda) (r : ℕ) :
    0 ≤ blockPrefactor lambda r := by
  unfold blockPrefactor
  positivity

theorem blockPrefactor_le_blockConstant {lambda : ℚ} (hlambda : 1 ≤ lambda)
    {r : ℕ} (hr : r < 8) : blockPrefactor lambda r ≤ blockConstant lambda := by
  unfold blockConstant
  exact Finset.single_le_sum (fun i _ => blockPrefactor_nonneg hlambda i)
    (Finset.mem_range.mpr hr)

/-- Elementary block refinement of the weighted rebel bound.

The hypotheses `hS` and `hR` are exactly the threshold comparison and the B-direction
Chernoff bound. The conclusion has no logarithms, real powers, or asymptotic constants. -/
theorem rebelDensity_le_block (R S k : ℕ) (lambda : ℚ)
    (hlambda : 1 ≤ lambda) (hS : 5 * k + 1 ≤ 8 * S)
    (hR : (R : ℚ) * lambda ^ S ≤ (1 + lambda) ^ k) :
    (R : ℚ) / 2 ^ k ≤
      blockPrefactor lambda (k % 8) * blockRatio lambda ^ (k / 8) := by
  have hlambda0 : 0 < lambda := by linarith
  let q := k / 8
  let r := k % 8
  have hk : k = 8 * q + r := by
    dsimp [q, r]
    omega
  have hr : r < 8 := by
    dsimp [r]
    exact Nat.mod_lt k (by norm_num)
  have hb : 5 * q + tailLift r ≤ S := by
    interval_cases r <;> norm_num [tailLift] <;> omega
  have hp : lambda ^ (5 * q + tailLift r) ≤ lambda ^ S :=
    pow_le_pow_right₀ hlambda hb
  have hcross : (R : ℚ) * lambda ^ (5 * q + tailLift r) ≤ (1 + lambda) ^ k :=
    (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg R)).trans hR
  have hdiv : (R : ℚ) / 2 ^ k ≤
      (1 + lambda) ^ k / (2 ^ k * lambda ^ (5 * q + tailLift r)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      (R : ℚ) * (2 ^ k * lambda ^ (5 * q + tailLift r)) =
          2 ^ k * ((R : ℚ) * lambda ^ (5 * q + tailLift r)) := by ring
      _ ≤ 2 ^ k * (1 + lambda) ^ k :=
        mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = (1 + lambda) ^ k * 2 ^ k := mul_comm _ _
  change (R : ℚ) / 2 ^ k ≤ blockPrefactor lambda r * blockRatio lambda ^ q
  calc
    (R : ℚ) / 2 ^ k ≤
        (1 + lambda) ^ k / (2 ^ k * lambda ^ (5 * q + tailLift r)) := hdiv
    _ = blockPrefactor lambda r * blockRatio lambda ^ q := by
      rw [hk]
      simp only [blockPrefactor, blockRatio, div_pow, mul_pow, pow_add, pow_mul]
      field_simp [hlambda0.ne']

theorem rebelDensity_le_uniform (R S k : ℕ) (lambda : ℚ)
    (hlambda : 1 ≤ lambda) (hS : 5 * k + 1 ≤ 8 * S)
    (hR : (R : ℚ) * lambda ^ S ≤ (1 + lambda) ^ k) :
    (R : ℚ) / 2 ^ k ≤ blockConstant lambda * blockRatio lambda ^ (k / 8) := by
  calc
    (R : ℚ) / 2 ^ k ≤
        blockPrefactor lambda (k % 8) * blockRatio lambda ^ (k / 8) :=
      rebelDensity_le_block R S k lambda hlambda hS hR
    _ ≤ blockConstant lambda * blockRatio lambda ^ (k / 8) :=
      mul_le_mul_of_nonneg_right
        (blockPrefactor_le_blockConstant hlambda (Nat.mod_lt k (by norm_num)))
        (pow_nonneg (blockRatio_nonneg hlambda) _)

/-- Unconditional rational convergence once the exact A/B estimates are supplied. -/
theorem tendsto_rebelDensity_of_block (R S : ℕ → ℕ) (lambda : ℚ)
    (hlambda : 1 ≤ lambda)
    (hS : ∀ k, 0 < k → 5 * k + 1 ≤ 8 * S k)
    (hR : ∀ k, (R k : ℚ) * lambda ^ S k ≤ (1 + lambda) ^ k)
    (hratio : blockRatio lambda < 1) :
    Tendsto (fun k => (R k : ℚ) / 2 ^ k) atTop (𝓝 0) := by
  have hp : Tendsto (fun k : ℕ => blockRatio lambda ^ (k / 8)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (blockRatio_nonneg hlambda) hratio).comp
      (Nat.tendsto_div_const_atTop (by norm_num))
  have htop : Tendsto
      (fun k : ℕ => blockConstant lambda * blockRatio lambda ^ (k / 8)) atTop (𝓝 0) := by
    simpa using hp.const_mul (blockConstant lambda)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
  · exact Eventually.of_forall fun k => by positivity
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact rebelDensity_le_uniform (R k) (S k) k lambda hlambda
      (hS k (by omega)) (hR k)

theorem tendsto_rebelDensity_two (R S : ℕ → ℕ)
    (hS : ∀ k, 0 < k → 5 * k + 1 ≤ 8 * S k)
    (hR : ∀ k, (R k : ℚ) * 2 ^ S k ≤ 3 ^ k) :
    Tendsto (fun k => (R k : ℚ) / 2 ^ k) atTop (𝓝 0) := by
  refine tendsto_rebelDensity_of_block R S 2 (by norm_num) hS ?_
    (by norm_num [blockRatio])
  have hbase : (1 + (2 : ℚ)) = 3 := by norm_num
  intro k
  simpa only [hbase] using hR k

theorem tendsto_rebelDensity_three_halves (R S : ℕ → ℕ)
    (hS : ∀ k, 0 < k → 5 * k + 1 ≤ 8 * S k)
    (hR : ∀ k, (R k : ℚ) * (3 / 2) ^ S k ≤ (5 / 2) ^ k) :
    Tendsto (fun k => (R k : ℚ) / 2 ^ k) atTop (𝓝 0) := by
  refine tendsto_rebelDensity_of_block R S (3 / 2) (by norm_num) hS ?_
    (by norm_num [blockRatio])
  have hbase : (1 + (3 / 2 : ℚ)) = 5 / 2 := by norm_num
  intro k
  simpa only [hbase] using hR k

@[simp] theorem blockRatio_two : blockRatio 2 = 6561 / 8192 := by
  norm_num [blockRatio]

@[simp] theorem blockRatio_three_halves : blockRatio (3 / 2) = 390625 / 497664 := by
  norm_num [blockRatio]

@[simp] theorem blockConstant_one : blockConstant 1 = 8 := by
  norm_num [blockConstant, blockPrefactor, tailLift, Finset.sum_range_succ]

@[simp] theorem blockConstant_two : blockConstant 2 = 20519 / 4096 := by
  norm_num [blockConstant, blockPrefactor, tailLift, Finset.sum_range_succ]

@[simp] theorem blockConstant_three_halves :
    blockConstant (3 / 2) = 717899 / 124416 := by
  norm_num [blockConstant, blockPrefactor, tailLift, Finset.sum_range_succ]

end CollatzWeightedTransfer

namespace CollatzWeightedTransfer
/-
Paste after m5's `A_integration.inc.lean`, m4's `RebelCountDecay.lean` core,
and the non-duplicate declarations from `TailIntegration.inc.lean`.

This adapter proves the exact A API consumed by `card_rebels_eq_binomialTail`.
It introduces no axioms or hypotheses about Collatz.
-/

open scoped BigOperators

theorem cycleOdds_le_time (n k : ℕ) : cycleOdds n k ≤ k := by
  induction k generalizing n with
  | zero => simp [cycleOdds]
  | succ k ih =>
      rw [cycleOdds_succ_apply]
      have htail := ih (acceleratedStep n)
      split_ifs <;> omega

/-- Individual parity-count fibers, not merely their weighted generating function. -/
theorem cycleOdds_fiber_card (K j : ℕ) :
    (Finset.univ.filter fun n : Fin (2 ^ K) => cycleOdds n.val K = j).card =
      K.choose j := by
  induction K generalizing j with
  | zero => cases j <;> simp [cycleOdds]
  | succ K ih =>
      let pair := parityPreimagePair (evenPreimage K) (oddPreimage K)
      have hpair : Function.Bijective pair := by
        apply parityPreimagePair_bijective (stepResidue K)
          (evenPreimage K) (oddPreimage K)
        · exact stepResidue_evenPreimage K
        · exact stepResidue_oddPreimage K
        · exact evenPreimage_ne_oddPreimage K
        · intro x
          exact preimage_eq_even_or_odd x rfl
      have hsum (j : ℕ) :
          (Finset.univ.filter fun n : Fin (2 ^ (K + 1)) =>
            cycleOdds n.val (K + 1) = j).card =
          (Finset.univ.filter fun n : Fin (2 ^ K) => cycleOdds n.val K = j).card +
          (Finset.univ.filter fun n : Fin (2 ^ K) =>
            cycleOdds n.val K + 1 = j).card := by
        calc
          (Finset.univ.filter fun n : Fin (2 ^ (K + 1)) =>
              cycleOdds n.val (K + 1) = j).card =
              ∑ n : Fin (2 ^ (K + 1)),
                if cycleOdds n.val (K + 1) = j then 1 else 0 := by
            symm
            simpa using Finset.sum_boole
              (fun n : Fin (2 ^ (K + 1)) => cycleOdds n.val (K + 1) = j) Finset.univ
          _ = ∑ p : Fin (2 ^ K) × Bool,
                if cycleOdds (pair p).val (K + 1) = j then 1 else 0 := by
            symm
            exact Fintype.sum_bijective pair hpair _ _ (fun _ => rfl)
          _ = (∑ r : Fin (2 ^ K), if cycleOdds r.val K + 1 = j then 1 else 0) +
                (∑ r : Fin (2 ^ K), if cycleOdds r.val K = j then 1 else 0) := by
            rw [Fintype.sum_prod_type]
            simp [pair, parityPreimagePair, Fintype.sum_bool, Finset.sum_add_distrib]
          _ = (∑ r : Fin (2 ^ K), if cycleOdds r.val K = j then 1 else 0) +
                (∑ r : Fin (2 ^ K), if cycleOdds r.val K + 1 = j then 1 else 0) :=
            Nat.add_comm _ _
          _ = (Finset.univ.filter fun n : Fin (2 ^ K) => cycleOdds n.val K = j).card +
                (Finset.univ.filter fun n : Fin (2 ^ K) =>
                  cycleOdds n.val K + 1 = j).card := by
            rw [Finset.sum_boole, Finset.sum_boole]
      cases j with
      | zero =>
          rw [hsum]
          have hzero : (Finset.univ.filter fun n : Fin (2 ^ K) =>
              cycleOdds n.val K + 1 = 0) = ∅ := by
            apply Finset.filter_false_of_mem
            intro n _hn
            simp
          rw [hzero, ih 0]
          simp
      | succ j =>
          rw [hsum]
          have hplus : (Finset.univ.filter fun n : Fin (2 ^ K) =>
              cycleOdds n.val K + 1 = j + 1) =
              (Finset.univ.filter fun n : Fin (2 ^ K) => cycleOdds n.val K = j) := by
            apply Finset.filter_congr
            intro n _hn
            simp
          rw [hplus, ih (j + 1), ih j, Nat.choose_succ_succ]
          exact Nat.add_comm _ _

/-- Closed-form exact rebel count, with both premises discharged by the adapter above. -/
theorem rebelCount_eq_binomialTail (k : ℕ) :
    rebelCount cycleOdds k = binomialTail k (minOddsForGrowth k) := by
  unfold rebelCount rebelResidues
  apply card_rebels_eq_binomialTail (fun n : Fin (2 ^ k) => cycleOdds n.val k) k
  · intro n
    exact cycleOdds_le_time n.val k
  · exact cycleOdds_fiber_card k

@[simp] theorem rebelCount_certificate_zero : rebelCount cycleOdds 0 = 1 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_zero]
  decide

@[simp] theorem rebelCount_certificate_one : rebelCount cycleOdds 1 = 1 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_one]
  decide

@[simp] theorem rebelCount_certificate_two : rebelCount cycleOdds 2 = 1 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_two]
  decide

@[simp] theorem rebelCount_certificate_three : rebelCount cycleOdds 3 = 4 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_three]
  decide

@[simp] theorem rebelCount_certificate_four : rebelCount cycleOdds 4 = 5 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_four]
  decide

@[simp] theorem rebelCount_certificate_five : rebelCount cycleOdds 5 = 6 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_five]
  decide

@[simp] theorem rebelCount_certificate_six : rebelCount cycleOdds 6 = 22 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_six]
  decide

/-- Fully discharged exponential decay for the actual Collatz rebel density at `λ = 2`. -/
theorem tendsto_rebelCountDensity_two :
    Tendsto (fun k => (rebelCount cycleOdds k : ℚ) / 2 ^ k) atTop (𝓝 0) := by
  refine tendsto_rebelDensity_two (rebelCount cycleOdds) minOddsForGrowth ?_ ?_
  · intro k hk
    exact minOddsForGrowth_linear_lower hk
  · intro k
    have hbase : (1 + (2 : ℚ)) = 3 := by norm_num
    simpa only [hbase] using rebelCount_chernoff cycleOdds
      (fun j x => sum_cycleOdds_pow x j) k 2 (by norm_num)

/-- Fully discharged exponential decay for the actual Collatz rebel density at `λ = 3/2`. -/
theorem tendsto_rebelCountDensity_three_halves :
    Tendsto (fun k => (rebelCount cycleOdds k : ℚ) / 2 ^ k) atTop (𝓝 0) := by
  refine tendsto_rebelDensity_three_halves (rebelCount cycleOdds) minOddsForGrowth ?_ ?_
  · intro k hk
    exact minOddsForGrowth_linear_lower hk
  · intro k
    have hbase : (1 + (3 / 2 : ℚ)) = 5 / 2 := by norm_num
    simpa only [hbase] using rebelCount_chernoff cycleOdds
      (fun j x => sum_cycleOdds_pow x j) k (3 / 2) (by norm_num)

end CollatzWeightedTransfer
