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
