import Mathlib

set_option warningAsError true
set_option autoImplicit false

namespace CollatzTransferOperator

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

end CollatzTransferOperator



namespace CollatzTransferOperator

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

namespace CollatzTransferOperator

open scoped BigOperators
/-- The disjoint union of the two specified preimages, tagged by a Boolean. -/
def twoPreimagePair {ι κ : Type*} (e o : κ → ι) (p : κ × Bool) : ι :=
  if p.2 then o p.1 else e p.1

/-- Koopman composition for an arbitrary finite-to-finite residue map. -/
def koopmanOf {ι κ : Type*} (q : ι → κ) (f : κ → ℚ) : ι → ℚ :=
  fun x ↦ f (q x)

/-- Transfer by averaging the two specified preimages. -/
def transferOfPreimages {ι κ : Type*} (e o : κ → ι) (ρ : ι → ℚ) : κ → ℚ :=
  fun r ↦ (1 / 2 : ℚ) * (ρ (e r) + ρ (o r))

/-- Exactly-two-preimages data gives a bijection from tagged output states to input states.

The completeness hypothesis is just the usual fiber enumeration specialized to `r = q x`. -/
theorem twoPreimagePair_bijective {ι κ : Type*} (q : ι → κ) (e o : κ → ι)
    (he : ∀ r, q (e r) = r) (ho : ∀ r, q (o r) = r)
    (hne : ∀ r, e r ≠ o r)
    (hcomplete : ∀ x, x = e (q x) ∨ x = o (q x)) :
    Function.Bijective (twoPreimagePair e o) := by
  constructor
  · rintro ⟨r, b⟩ ⟨s, c⟩ h
    have hrs : r = s := by
      cases b <;> cases c <;>
        simpa [twoPreimagePair, he, ho] using congrArg q h
    subst s
    cases b <;> cases c
    · rfl
    · have h' : e r = o r := by simpa [twoPreimagePair] using h
      exact (hne r h').elim
    · have h' : o r = e r := by simpa [twoPreimagePair] using h
      exact (hne r h'.symm).elim
    · rfl
  · intro x
    rcases hcomplete x with hx | hx
    · exact ⟨(q x, false), by simpa [twoPreimagePair] using hx.symm⟩
    · exact ⟨(q x, true), by simpa [twoPreimagePair] using hx.symm⟩

/-- Exact Koopman/transfer duality, including the stated outer factor `2`. -/
theorem sum_duality_of_twoPreimages {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → κ) (e o : κ → ι)
    (he : ∀ r, q (e r) = r) (ho : ∀ r, q (o r) = r)
    (hne : ∀ r, e r ≠ o r)
    (hcomplete : ∀ x, x = e (q x) ∨ x = o (q x))
    (f : κ → ℚ) (ρ : ι → ℚ) :
    (∑ x, koopmanOf q f x * ρ x) =
      2 * ∑ r, f r * transferOfPreimages e o ρ r := by
  let pair := twoPreimagePair e o
  have hpair : Function.Bijective pair :=
    twoPreimagePair_bijective q e o he ho hne hcomplete
  calc
    (∑ x, koopmanOf q f x * ρ x) =
        ∑ p : κ × Bool, f (q (pair p)) * ρ (pair p) := by
      symm
      exact Fintype.sum_bijective pair hpair _ _ (fun _ ↦ rfl)
    _ = ∑ r, (f r * ρ (e r) + f r * ρ (o r)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r _
      rw [Fintype.sum_bool]
      simp [pair, twoPreimagePair, he, ho]
      ring
    _ = 2 * ∑ r, f r * transferOfPreimages e o ρ r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp only [transferOfPreimages]
      ring

/-- The transfer operator undoes Koopman composition on each two-point fibre. -/
theorem transferOfPreimages_koopmanOf {ι κ : Type*} (q : ι → κ) (e o : κ → ι)
    (he : ∀ r, q (e r) = r) (ho : ∀ r, q (o r) = r) (μ : κ → ℚ) :
    transferOfPreimages e o (koopmanOf q μ) = μ := by
  funext r
  simp only [transferOfPreimages, koopmanOf, he, ho]
  ring

/-- The constant-one vector is invariant for every choice of the two preimage functions. -/
theorem transferOfPreimages_uniform_measure_invariant {ι κ : Type*}
    (e o : κ → ι) :
    transferOfPreimages e o (fun _ ↦ 1) = fun _ ↦ 1 := by
  funext r
  norm_num [transferOfPreimages]

/- Integration fragment.  Place after the canonical core, the A preimage
   declarations, and TwoPreimageDuality.lean, inside namespace
   CollatzTransferOperator.  It deliberately does not redefine core names. -/

/-- Koopman composition with the accelerated-step residue map. -/
def koopmanOp (K : ℕ) (f : Obs K) : Obs (K + 1) :=
  fun x ↦ f (stepResidue K x.val)

/-- Transfer by averaging the even and odd preimages. -/
def transferOp (K : ℕ) (ρ : Obs (K + 1)) : Obs K :=
  fun r ↦ (1 / 2 : ℚ) * (ρ (evenPreimage K r) + ρ (oddPreimage K r))

lemma stepResidue_evenPreimage (K : ℕ) (r : Fin (2 ^ K)) :
    stepResidue K (evenPreimage K r).val = r := by
  apply Fin.ext
  exact evenPreimage_mod K r

lemma stepResidue_oddPreimage (K : ℕ) (r : Fin (2 ^ K)) :
    stepResidue K (oddPreimage K r).val = r := by
  apply Fin.ext
  exact oddPreimage_mod K r

/-- Duality packaged against a generic two-preimage interface. -/
theorem koopman_transfer_duality_of_preimages (K : ℕ)
    (he : ∀ r, stepResidue K (evenPreimage K r).val = r)
    (ho : ∀ r, stepResidue K (oddPreimage K r).val = r)
    (hne : ∀ r, evenPreimage K r ≠ oddPreimage K r)
    (hpreimages : ∀ (x : Fin (2 ^ (K + 1))) (r : Fin (2 ^ K)),
      stepResidue K x.val = r →
        x = evenPreimage K r ∨ x = oddPreimage K r)
    (f : Obs K) (ρ : Obs (K + 1)) :
    (∑ x, koopmanOp K f x * ρ x) =
      2 * ∑ r, f r * transferOp K ρ r := by
  have hcomplete : ∀ x : Fin (2 ^ (K + 1)),
      x = evenPreimage K (stepResidue K x.val) ∨
        x = oddPreimage K (stepResidue K x.val) := by
    intro x
    exact hpreimages x (stepResidue K x.val) rfl
  simpa only [koopmanOp, transferOp, koopmanOf, transferOfPreimages] using
    (sum_duality_of_twoPreimages
      (fun x ↦ stepResidue K x.val) (evenPreimage K) (oddPreimage K)
      he ho hne hcomplete f ρ)

/-- Exact Koopman/transfer duality, with the required outer factor `2`. -/
theorem koopman_transfer_duality (K : ℕ) (f : Obs K) (ρ : Obs (K + 1)) :
    (∑ x : Fin (2 ^ (K + 1)), koopmanOp K f x * ρ x) =
      2 * ∑ r : Fin (2 ^ K), f r * transferOp K ρ r := by
  have hpreimages : ∀ (x : Fin (2 ^ (K + 1))) (r : Fin (2 ^ K)),
      stepResidue K x.val = r →
        x = evenPreimage K r ∨ x = oddPreimage K r := by
    intro x r hx
    apply preimage_eq_even_or_odd x
    exact congrArg (fun z : Fin (2 ^ K) ↦ z.val) hx
  exact koopman_transfer_duality_of_preimages K
    (stepResidue_evenPreimage K) (stepResidue_oddPreimage K)
    (evenPreimage_ne_oddPreimage K) hpreimages f ρ

/-- Uniform invariance is independent of the arithmetic of the preimages. -/
theorem uniform_measure_invariant (K : ℕ) :
    transferOp K (fun _ ↦ (1 : ℚ)) = fun _ ↦ 1 := by
  funext r
  norm_num [transferOp]

/-- Valid companion identity: transfer after Koopman is the identity.

This is not the same as transfer after periodic extension by the unadvanced
residue; the latter claimed identity is refuted already at `K = 1`. -/
theorem transferOp_koopmanOp (K : ℕ) (μ : Obs K) :
    transferOp K (koopmanOp K μ) = μ := by
  funext r
  simp only [transferOp, koopmanOp,
    stepResidue_evenPreimage, stepResidue_oddPreimage]
  ring

end CollatzTransferOperator
namespace CollatzTransferOperator

open scoped BigOperators
open scoped Matrix

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Periodic extension of an observable to the next dyadic level. -/
def periodicExtend (K : ℕ) (μ : Obs K) : Obs (K + 1) :=
  fun x => μ (residue K x.val)

/-- Rational matrix of the truncated transfer operator. -/
def truncMatrix (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  fun r x =>
    (if (evenPreimage K r).val % 2 ^ K = x.val then (1 / 2 : ℚ) else 0) +
    (if (oddPreimage K r).val % 2 ^ K = x.val then (1 / 2 : ℚ) else 0)

/-- Truncated transfer as exact matrix-vector action. -/
def truncTransfer (K : ℕ) (μ : Obs K) : Obs K :=
  (truncMatrix K) *ᵥ μ

/-- The matrix action is literally transfer after periodic extension. -/
theorem truncTransfer_eq_transfer_periodic (K : ℕ) (μ : Obs K) :
    truncTransfer K μ = transferOp K (periodicExtend K μ) := by
  funext r
  have he (x : Fin (2 ^ K)) :
      (evenPreimage K r).val % 2 ^ K = x.val ↔
        residue K (evenPreimage K r).val = x := by
    rw [Fin.ext_iff]
    rfl
  have ho (x : Fin (2 ^ K)) :
      (oddPreimage K r).val % 2 ^ K = x.val ↔
        residue K (oddPreimage K r).val = x := by
    rw [Fin.ext_iff]
    rfl
  simp only [truncTransfer, truncMatrix, Matrix.mulVec_apply_eq_sum,
    transferOp, periodicExtend, add_mul, Finset.sum_add_distrib, he, ho,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Iterating the operator is multiplication by the corresponding matrix power. -/
theorem truncTransfer_iterate (K : ℕ) (m : ℕ) (μ : Obs K) :
    (truncTransfer K)^[m] μ = (truncMatrix K ^ m) *ᵥ μ := by
  induction m with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      change (truncMatrix K) *ᵥ ((truncMatrix K ^ m) *ᵥ μ) =
        (truncMatrix K ^ (m + 1)) *ᵥ μ
      rw [pow_succ']
      exact Matrix.mulVec_mulVec (M := truncMatrix K) (N := truncMatrix K ^ m) (v := μ)

/-- The rank-one matrix of the uniform projection. -/
def uniformMatrix (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  fun _ _ => (1 / (2 ^ K : ℚ))

/-- Total mass of a finite rational observable. -/
def mass {K : ℕ} (μ : Obs K) : ℚ := ∑ r, μ r

/-- Uniform probability density. -/
def uniformProb (K : ℕ) : Obs K := fun _ => (1 / (2 ^ K : ℚ))

/-- Action of the uniform projection on an arbitrary observable. -/
theorem uniformMatrix_mulVec (K : ℕ) (μ : Obs K) (r : Fin (2 ^ K)) :
    (uniformMatrix K *ᵥ μ) r = (mass μ) / (2 ^ K : ℚ) := by
  simp only [uniformMatrix, Matrix.mulVec_apply_eq_sum, mass]
  rw [← Finset.mul_sum]
  ring

/-- Every iterate of a stationary observable is stationary. -/
theorem iterate_stationary {α : Type*} (T : α → α) {μ : α}
    (h : T μ = μ) (m : ℕ) : T^[m] μ = μ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, h]

/-- Natural adjacency counts of the two residue preimages. -/
def truncNatMatrix (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℕ :=
  fun r x =>
    (if (evenPreimage K r).val % 2 ^ K = x.val then 1 else 0) +
    (if (oddPreimage K r).val % 2 ^ K = x.val then 1 else 0)

/-- The all-ones natural matrix. -/
def natOnesMatrix (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℕ :=
  fun _ _ => 1

/-- Sparse natural transfer: sum over the two residue preimages. -/
def natTruncTransfer (K : ℕ) (μ : Fin (2 ^ K) → ℕ) : Fin (2 ^ K) → ℕ :=
  fun r => μ (residue K (evenPreimage K r).val) +
    μ (residue K (oddPreimage K r).val)

/-- The sparse action agrees with the natural adjacency matrix. -/
theorem natTruncTransfer_eq_mulVec (K : ℕ) (μ : Fin (2 ^ K) → ℕ) :
    natTruncTransfer K μ = (truncNatMatrix K) *ᵥ μ := by
  funext r
  have he (x : Fin (2 ^ K)) :
      (evenPreimage K r).val % 2 ^ K = x.val ↔
        residue K (evenPreimage K r).val = x := by
    rw [Fin.ext_iff]
    rfl
  have ho (x : Fin (2 ^ K)) :
      (oddPreimage K r).val % 2 ^ K = x.val ↔
        residue K (oddPreimage K r).val = x := by
    rw [Fin.ext_iff]
    rfl
  simp only [natTruncTransfer, truncNatMatrix, Matrix.mulVec_apply_eq_sum,
    add_mul, Finset.sum_add_distrib, he, ho, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Iterating sparse transfer is multiplication by the adjacency-matrix power. -/
theorem natTruncTransfer_iterate (K : ℕ) (m : ℕ) (μ : Fin (2 ^ K) → ℕ) :
    (natTruncTransfer K)^[m] μ = (truncNatMatrix K ^ m) *ᵥ μ := by
  induction m with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, natTruncTransfer_eq_mulVec]
      rw [pow_succ']
      exact Matrix.mulVec_mulVec (M := truncNatMatrix K) (N := truncNatMatrix K ^ m) (v := μ)

/-- Sparse kernel certificate: after four steps every initial basis vector
has one path to every output state. -/
theorem natTruncTransfer_basis_four (x : Fin (2 ^ 4)) :
    (natTruncTransfer 4)^[4] (Pi.single x 1) = (fun _ => 1) := by
  funext r
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x r
  set_option maxRecDepth 10000 in
    decide


/-- Basis vectors determine every matrix entry. -/
theorem truncNatMatrix_pow_of_basis {K m : ℕ}
    (h : ∀ x : Fin (2 ^ K),
      (natTruncTransfer K)^[m] (Pi.single x 1) = (fun _ => 1)) :
    truncNatMatrix K ^ m = natOnesMatrix K := by
  apply Matrix.ext_of_mulVec_single
  intro x
  rw [← natTruncTransfer_iterate, h]
  ext r
  simp [natOnesMatrix]

/-- The natural adjacency matrix embedded in the rationals. -/
def ratNatMatrix (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  (truncNatMatrix K).map (Nat.castRingHom ℚ)

/-- Halving both preimage contributions is scalar multiplication by one half. -/
theorem truncMatrix_eq_smul_ratNat (K : ℕ) :
    truncMatrix K = (1 / 2 : ℚ) • ratNatMatrix K := by
  ext r x
  simp only [truncMatrix, ratNatMatrix, truncNatMatrix, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- Scalar factors pass through matrix powers. -/
theorem matrix_smul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℚ) (M : Matrix ι ι ℚ) (m : ℕ) :
    (c • M) ^ m = c ^ m • M ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [pow_succ, ih, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [mul_comm c (c ^ m)]

/-- The natural power certificate at K=4. -/
theorem truncNatMatrix_pow_four : truncNatMatrix 4 ^ 4 = natOnesMatrix 4 :=
  truncNatMatrix_pow_of_basis natTruncTransfer_basis_four

/-- The rational uniform projection certificate at K=4. -/
theorem truncMatrix_pow_four : truncMatrix 4 ^ 4 = uniformMatrix 4 := by
  rw [truncMatrix_eq_smul_ratNat, matrix_smul_pow]
  rw [ratNatMatrix, ← Matrix.map_pow (truncNatMatrix 4) (Nat.castRingHom ℚ) 4]
  rw [truncNatMatrix_pow_four]
  ext r x
  simp [natOnesMatrix, uniformMatrix]

/-- Row 0 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_0 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (0 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 1 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_1 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (1 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 2 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_2 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (2 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 3 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_3 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (3 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 4 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_4 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (4 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 5 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_5 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (5 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 6 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_6 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (6 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 7 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_7 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (7 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 8 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_8 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (8 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 9 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_9 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (9 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 10 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_10 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (10 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 11 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_11 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (11 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 12 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_12 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (12 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 13 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_13 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (13 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 14 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_14 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (14 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 15 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_15 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (15 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 16 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_16 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (16 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 17 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_17 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (17 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 18 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_18 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (18 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 19 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_19 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (19 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 20 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_20 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (20 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 21 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_21 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (21 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 22 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_22 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (22 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 23 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_23 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (23 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 24 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_24 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (24 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 25 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_25 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (25 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 26 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_26 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (26 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 27 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_27 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (27 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 28 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_28 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (28 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 29 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_29 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (29 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 30 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_30 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (30 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 31 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_31 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (31 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 32 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_32 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (32 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 33 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_33 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (33 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 34 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_34 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (34 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 35 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_35 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (35 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 36 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_36 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (36 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 37 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_37 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (37 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 38 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_38 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (38 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 39 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_39 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (39 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 40 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_40 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (40 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 41 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_41 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (41 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 42 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_42 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (42 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 43 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_43 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (43 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 44 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_44 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (44 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 45 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_45 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (45 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 46 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_46 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (46 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 47 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_47 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (47 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 48 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_48 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (48 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 49 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_49 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (49 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 50 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_50 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (50 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 51 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_51 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (51 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 52 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_52 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (52 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 53 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_53 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (53 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 54 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_54 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (54 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 55 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_55 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (55 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 56 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_56 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (56 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 57 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_57 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (57 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 58 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_58 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (58 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 59 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_59 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (59 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 60 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_60 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (60 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 61 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_61 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (61 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 62 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_62 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (62 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 63 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_63 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (63 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- After six steps every initial basis vector has one path to every output. -/
theorem natTruncTransfer_basis_six (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) = (fun _ => 1) := by
  funext r
  fin_cases r
  · exact natTruncTransfer_basis_six_row_0 x
  · exact natTruncTransfer_basis_six_row_1 x
  · exact natTruncTransfer_basis_six_row_2 x
  · exact natTruncTransfer_basis_six_row_3 x
  · exact natTruncTransfer_basis_six_row_4 x
  · exact natTruncTransfer_basis_six_row_5 x
  · exact natTruncTransfer_basis_six_row_6 x
  · exact natTruncTransfer_basis_six_row_7 x
  · exact natTruncTransfer_basis_six_row_8 x
  · exact natTruncTransfer_basis_six_row_9 x
  · exact natTruncTransfer_basis_six_row_10 x
  · exact natTruncTransfer_basis_six_row_11 x
  · exact natTruncTransfer_basis_six_row_12 x
  · exact natTruncTransfer_basis_six_row_13 x
  · exact natTruncTransfer_basis_six_row_14 x
  · exact natTruncTransfer_basis_six_row_15 x
  · exact natTruncTransfer_basis_six_row_16 x
  · exact natTruncTransfer_basis_six_row_17 x
  · exact natTruncTransfer_basis_six_row_18 x
  · exact natTruncTransfer_basis_six_row_19 x
  · exact natTruncTransfer_basis_six_row_20 x
  · exact natTruncTransfer_basis_six_row_21 x
  · exact natTruncTransfer_basis_six_row_22 x
  · exact natTruncTransfer_basis_six_row_23 x
  · exact natTruncTransfer_basis_six_row_24 x
  · exact natTruncTransfer_basis_six_row_25 x
  · exact natTruncTransfer_basis_six_row_26 x
  · exact natTruncTransfer_basis_six_row_27 x
  · exact natTruncTransfer_basis_six_row_28 x
  · exact natTruncTransfer_basis_six_row_29 x
  · exact natTruncTransfer_basis_six_row_30 x
  · exact natTruncTransfer_basis_six_row_31 x
  · exact natTruncTransfer_basis_six_row_32 x
  · exact natTruncTransfer_basis_six_row_33 x
  · exact natTruncTransfer_basis_six_row_34 x
  · exact natTruncTransfer_basis_six_row_35 x
  · exact natTruncTransfer_basis_six_row_36 x
  · exact natTruncTransfer_basis_six_row_37 x
  · exact natTruncTransfer_basis_six_row_38 x
  · exact natTruncTransfer_basis_six_row_39 x
  · exact natTruncTransfer_basis_six_row_40 x
  · exact natTruncTransfer_basis_six_row_41 x
  · exact natTruncTransfer_basis_six_row_42 x
  · exact natTruncTransfer_basis_six_row_43 x
  · exact natTruncTransfer_basis_six_row_44 x
  · exact natTruncTransfer_basis_six_row_45 x
  · exact natTruncTransfer_basis_six_row_46 x
  · exact natTruncTransfer_basis_six_row_47 x
  · exact natTruncTransfer_basis_six_row_48 x
  · exact natTruncTransfer_basis_six_row_49 x
  · exact natTruncTransfer_basis_six_row_50 x
  · exact natTruncTransfer_basis_six_row_51 x
  · exact natTruncTransfer_basis_six_row_52 x
  · exact natTruncTransfer_basis_six_row_53 x
  · exact natTruncTransfer_basis_six_row_54 x
  · exact natTruncTransfer_basis_six_row_55 x
  · exact natTruncTransfer_basis_six_row_56 x
  · exact natTruncTransfer_basis_six_row_57 x
  · exact natTruncTransfer_basis_six_row_58 x
  · exact natTruncTransfer_basis_six_row_59 x
  · exact natTruncTransfer_basis_six_row_60 x
  · exact natTruncTransfer_basis_six_row_61 x
  · exact natTruncTransfer_basis_six_row_62 x
  · exact natTruncTransfer_basis_six_row_63 x

/-- The natural power certificate at K=6. -/
theorem truncNatMatrix_pow_six : truncNatMatrix 6 ^ 6 = natOnesMatrix 6 :=
  truncNatMatrix_pow_of_basis natTruncTransfer_basis_six

/-- The rational uniform projection certificate at K=6. -/
theorem truncMatrix_pow_six : truncMatrix 6 ^ 6 = uniformMatrix 6 := by
  rw [truncMatrix_eq_smul_ratNat, matrix_smul_pow]
  rw [ratNatMatrix, ← Matrix.map_pow (truncNatMatrix 6) (Nat.castRingHom ℚ) 6]
  rw [truncNatMatrix_pow_six]
  ext r x
  simp [natOnesMatrix, uniformMatrix]

/-- A state unreachable from the two basis vector after three steps at K=4. -/
theorem truncTransfer_basis_three_at_two :
    (truncTransfer 4)^[3] (Pi.single (2 : Fin (2 ^ 4)) (1 : ℚ)) (2 : Fin (2 ^ 4)) = 0 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    truncTransfer_eq_transfer_periodic, transferOp, periodicExtend, residue,
    oddPreimage, coprimeMulMod, Nat.chineseRemainder, Nat.chineseRemainder',
    Nat.xgcd, Nat.xgcdAux, Nat.strongRec, Int.toNat, Pi.single_apply, Fin.ext_iff]

/-- Three steps are not yet mixing at K=4. -/
theorem truncMatrix_pow_three_ne_uniform_four : truncMatrix 4 ^ 3 ≠ uniformMatrix 4 := by
  intro h
  have hi := truncTransfer_iterate 4 3 (Pi.single (2 : Fin (2 ^ 4)) (1 : ℚ))
  rw [h] at hi
  have h2 := congrFun hi (2 : Fin (2 ^ 4))
  rw [truncTransfer_basis_three_at_two] at h2
  norm_num [uniformMatrix, Matrix.mulVec_single_one] at h2

/-- A state unreachable from the two basis vector after five steps at K=6. -/
theorem truncTransfer_basis_five_at_two :
    (truncTransfer 6)^[5] (Pi.single (2 : Fin (2 ^ 6)) (1 : ℚ)) (2 : Fin (2 ^ 6)) = 0 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    truncTransfer_eq_transfer_periodic, transferOp, periodicExtend, residue,
    oddPreimage, coprimeMulMod, Nat.chineseRemainder, Nat.chineseRemainder',
    Nat.xgcd, Nat.xgcdAux, Nat.strongRec, Int.toNat, Pi.single_apply, Fin.ext_iff]

/-- Five steps are not yet mixing at K=6. -/
theorem truncMatrix_pow_five_ne_uniform_six : truncMatrix 6 ^ 5 ≠ uniformMatrix 6 := by
  intro h
  have hi := truncTransfer_iterate 6 5 (Pi.single (2 : Fin (2 ^ 6)) (1 : ℚ))
  rw [h] at hi
  have h2 := congrFun hi (2 : Fin (2 ^ 6))
  rw [truncTransfer_basis_five_at_two] at h2
  norm_num [uniformMatrix, Matrix.mulVec_single_one] at h2


/-- Exact finite-time mixing at K = 4. -/
theorem truncTransfer_pow_uniform_four (μ : Obs 4) :
    (truncTransfer 4)^[4] μ = (mass μ) • uniformProb 4 := by
  rw [truncTransfer_iterate, truncMatrix_pow_four]
  funext r
  rw [uniformMatrix_mulVec]
  simp [uniformProb, mass, div_eq_mul_inv]

/-- Exact finite-time mixing at K = 6. -/
theorem truncTransfer_pow_uniform_six (μ : Obs 6) :
    (truncTransfer 6)^[6] μ = (mass μ) • uniformProb 6 := by
  rw [truncTransfer_iterate, truncMatrix_pow_six]
  funext r
  rw [uniformMatrix_mulVec]
  simp [uniformProb, mass, div_eq_mul_inv]

/-- Any stationary observable at K = 4 has the mass-weighted uniform form. -/
theorem stationary_uniform_four {μ : Obs 4} (h : truncTransfer 4 μ = μ) :
    μ = (mass μ) • uniformProb 4 := by
  have hpow := truncTransfer_pow_uniform_four μ
  rw [iterate_stationary (truncTransfer 4) h 4] at hpow
  exact hpow

/-- Any stationary observable at K = 6 has the mass-weighted uniform form. -/
theorem stationary_uniform_six {μ : Obs 6} (h : truncTransfer 6 μ = μ) :
    μ = (mass μ) • uniformProb 6 := by
  have hpow := truncTransfer_pow_uniform_six μ
  rw [iterate_stationary (truncTransfer 6) h 6] at hpow
  exact hpow

/-- Mean-zero vectors are annihilated exactly after four steps at K = 4. -/
theorem meanZero_vanishes_four {μ : Obs 4} (hμ : mass μ = 0) :
    (truncTransfer 4)^[4] μ = 0 := by
  rw [truncTransfer_pow_uniform_four, hμ, zero_smul]

/-- Mean-zero vectors are annihilated exactly after six steps at K = 6. -/
theorem meanZero_vanishes_six {μ : Obs 6} (hμ : mass μ = 0) :
    (truncTransfer 6)^[6] μ = 0 := by
  rw [truncTransfer_pow_uniform_six, hμ, zero_smul]

end CollatzTransferOperator


/- Consequences of the actual periodic truncation, adapted to the canonical
matrix definition. The false concrete identity adapter is deliberately absent. -/

namespace CollatzTransferOperator

open scoped BigOperators

@[simp] theorem truncTransfer_apply (K : ℕ) (μ : Obs K) (r : Fin (2 ^ K)) :
    truncTransfer K μ r = (1 / 2 : ℚ) *
      (μ (residue K (evenPreimage K r).val) +
        μ (residue K (oddPreimage K r).val)) := by
  rw [truncTransfer_eq_transfer_periodic]
  rfl

/-- The all-ones observable, normalized as in the transfer problem. -/
def uniform (K : ℕ) : Obs K := fun _ => 1

/-- The explicit product parametrization `r + 2 ^ K * q` of extended states. -/
def extendedEquiv (K : ℕ) : Fin 2 × Fin (2 ^ K) ≃ Fin (2 ^ (K + 1)) :=
  finProdFinEquiv.trans (finCongr (by
    simp only [pow_succ]
    exact Nat.mul_comm _ _))

@[simp] theorem extendedEquiv_val (K : ℕ) (q : Fin 2) (r : Fin (2 ^ K)) :
    (extendedEquiv K (q, r)).val = r.val + 2 ^ K * q.val := rfl

@[simp] theorem residue_extendedEquiv (K : ℕ) (q : Fin 2) (r : Fin (2 ^ K)) :
    residue K (extendedEquiv K (q, r)).val = r := by
  apply Fin.ext
  change (r.val + 2 ^ K * q.val) % 2 ^ K = r.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]

/-- Periodic extension exactly doubles mass. -/
theorem mass_periodicExtend (K : ℕ) (μ : Obs K) :
    mass (periodicExtend K μ) = 2 * mass μ := by
  classical
  calc
    mass (periodicExtend K μ) =
        ∑ qr : Fin 2 × Fin (2 ^ K), periodicExtend K μ (extendedEquiv K qr) := by
      symm
      exact Fintype.sum_equiv (extendedEquiv K) _ _ (fun _ => rfl)
    _ = ∑ qr : Fin 2 × Fin (2 ^ K), μ qr.2 := by
      apply Finset.sum_congr rfl
      intro qr _
      rcases qr with ⟨q, r⟩
      simp only [periodicExtend, residue_extendedEquiv]
    _ = 2 * mass μ := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [mass, two_mul]

/-- B's exact duality with the constant-one test function shows that transfer
halves mass. -/
theorem mass_transferOp (K : ℕ) (ρ : Obs (K + 1)) :
    mass (transferOp K ρ) = (1 / 2 : ℚ) * mass ρ := by
  have h : (∑ x : Fin (2 ^ (K + 1)), ρ x) =
      2 * ∑ r : Fin (2 ^ K), transferOp K ρ r := by
    simpa only [koopmanOp, one_mul] using
      (koopman_transfer_duality K (fun _ => (1 : ℚ)) ρ)
  change (∑ r : Fin (2 ^ K), transferOp K ρ r) =
    (1 / 2 : ℚ) * ∑ x : Fin (2 ^ (K + 1)), ρ x
  rw [h]
  ring

/-- Mass preservation for the actual truncated transfer. -/
theorem mass_truncTransfer (K : ℕ) (μ : Obs K) :
    mass (truncTransfer K μ) = mass μ := by
  rw [truncTransfer_eq_transfer_periodic, mass_transferOp, mass_periodicExtend]
  ring

/-- Nonnegativity preservation for the actual truncated transfer. -/
theorem truncTransfer_nonneg (K : ℕ) (μ : Obs K)
    (hμ : ∀ r, 0 ≤ μ r) (r : Fin (2 ^ K)) : 0 ≤ truncTransfer K μ r := by
  rw [truncTransfer_apply]
  exact mul_nonneg (by norm_num) (add_nonneg (hμ _) (hμ _))

/-- Strict positivity preservation for the actual truncated transfer. -/
theorem truncTransfer_pos (K : ℕ) (μ : Obs K)
    (hμ : ∀ r, 0 < μ r) (r : Fin (2 ^ K)) : 0 < truncTransfer K μ r := by
  rw [truncTransfer_apply]
  exact mul_pos (by norm_num) (add_pos (hμ _) (hμ _))

/-- The all-ones observable is stationary. This does not assert that every
observable is stationary. -/
theorem uniform_stationary_truncTransfer (K : ℕ) :
    truncTransfer K (uniform K) = uniform K := by
  funext r
  rw [truncTransfer_apply]
  norm_num [uniform]

@[simp] theorem trunc_rat_half_norm : ‖(1 / 2 : ℚ)‖ = (1 / 2 : ℝ) := by
  change ‖((1 / 2 : ℚ) : ℝ)‖ = (1 / 2 : ℝ)
  norm_num

/-- The actual truncated transfer is nonexpansive in the finite sup norm. -/
theorem truncTransfer_norm_le (K : ℕ) (μ : Obs K) :
    ‖truncTransfer K μ‖ ≤ ‖μ‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg μ)).mpr
  intro r
  calc
    ‖truncTransfer K μ r‖ = ‖(1 / 2 : ℚ) *
        (μ (residue K (evenPreimage K r).val) +
          μ (residue K (oddPreimage K r).val))‖ := by rw [truncTransfer_apply]
    _ = ‖(1 / 2 : ℚ)‖ * ‖μ (residue K (evenPreimage K r).val) +
          μ (residue K (oddPreimage K r).val)‖ := norm_mul _ _
    _ ≤ ‖(1 / 2 : ℚ)‖ * (‖μ (residue K (evenPreimage K r).val)‖ +
          ‖μ (residue K (oddPreimage K r).val)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = (1 / 2 : ℝ) * (‖μ (residue K (evenPreimage K r).val)‖ +
          ‖μ (residue K (oddPreimage K r).val)‖) := by rw [trunc_rat_half_norm]
    _ ≤ (1 / 2 : ℝ) * (‖μ‖ + ‖μ‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (norm_le_pi_norm μ _) (norm_le_pi_norm μ _)) (by norm_num)
    _ = ‖μ‖ := by ring

/-- A non-stationary point refutes function-level identity. -/
theorem ne_id_of_not_stationary {α : Type*} {T : α → α} {x : α} (h : T x ≠ x) :
    T ≠ id := by
  intro hT
  apply h
  simp [hT]

/-- The even preimage of zero at `K = 1` is zero. -/
lemma evenPreimage_one_zero : evenPreimage 1 (0 : Fin (2 ^ 1)) = (0 : Fin (2 ^ (1 + 1))) := by
  apply Fin.ext
  norm_num [evenPreimage]

/-- A's parity-separated uniqueness identifies the odd preimage of zero at
`K = 1` as the natural number one, without evaluating a modular inverse. -/
lemma oddPreimage_one_zero : oddPreimage 1 (0 : Fin (2 ^ 1)) = (1 : Fin (2 ^ (1 + 1))) := by
  symm
  apply preimage_unique_of_odd
  · norm_num [Nat.odd_iff]
  · norm_num [acceleratedStep, Nat.even_iff]

/-- Exact `K = 1` calculation on the point mass at zero. -/
theorem truncTransfer_one_delta_at_zero :
    truncTransfer 1 (Pi.single (0 : Fin (2 ^ 1)) (1 : ℚ)) (0 : Fin (2 ^ 1)) =
      (1 / 2 : ℚ) := by
  rw [truncTransfer_apply, evenPreimage_one_zero, oddPreimage_one_zero]
  norm_num [residue, Pi.single_apply, Fin.ext_iff]

/-- REFUTED: standard periodic truncation is not the identity, already at
`K = 1`; in particular, not every observable is stationary. -/
theorem truncTransfer_one_delta_not_stationary :
    truncTransfer 1 (Pi.single (0 : Fin (2 ^ 1)) (1 : ℚ)) ≠
      Pi.single (0 : Fin (2 ^ 1)) (1 : ℚ) := by
  intro h
  have h0 := congrFun h (0 : Fin (2 ^ 1))
  rw [truncTransfer_one_delta_at_zero] at h0
  norm_num [Pi.single_apply] at h0

theorem truncTransfer_one_ne_id : truncTransfer 1 ≠ id :=
  ne_id_of_not_stationary truncTransfer_one_delta_not_stationary

/-- Four signed point masses: `+1` at `a,b` and `-1` at `c,d`. -/
def fourSign {K : ℕ} (a b c d : Fin (2 ^ K)) : Obs K :=
  Pi.single a (1 : ℚ) + Pi.single b (1 : ℚ) - Pi.single c (1 : ℚ) - Pi.single d (1 : ℚ)

theorem mass_fourSign {K : ℕ} (a b c d : Fin (2 ^ K)) : mass (fourSign a b c d) = 0 := by
  classical
  simp [mass, fourSign, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- At four pairwise-distinct states, `fourSign` has sup norm one. -/
theorem fourSign_norm_eq_one {K : ℕ} {a b c d : Fin (2 ^ K)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ‖fourSign a b c d‖ = 1 := by
  classical
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))).mpr
    intro r
    by_cases hra : r = a
    · subst r
      norm_num [fourSign, Pi.single_apply, hab, hac, had]
    by_cases hrb : r = b
    · subst r
      norm_num [fourSign, Pi.single_apply, Ne.symm hab, hbc, hbd]
    by_cases hrc : r = c
    · subst r
      norm_num [fourSign, Pi.single_apply, Ne.symm hac, Ne.symm hbc, hcd]
    by_cases hrd : r = d
    · subst r
      norm_num [fourSign, Pi.single_apply, Ne.symm had, Ne.symm hbd, Ne.symm hcd]
    · norm_num [fourSign, Pi.single_apply, hra, hrb, hrc, hrd]
  · have h := norm_le_pi_norm (fourSign a b c d) a
    have ha : fourSign a b c d a = 1 := by
      simp [fourSign, hab, hac, had]
    rw [ha] at h
    norm_num at h
    exact h

/-- The shared exact G witness: `+1` at `1,4`, `-1` at `3,10`, zero elsewhere. -/
def contractionWitness4 : Obs 4 :=
  fourSign (1 : Fin (2 ^ 4)) (4 : Fin (2 ^ 4)) (3 : Fin (2 ^ 4)) (10 : Fin (2 ^ 4))

/-- The same four signed states in `Fin (2 ^ 6)`. -/
def contractionWitness6 : Obs 6 :=
  fourSign (1 : Fin (2 ^ 6)) (4 : Fin (2 ^ 6)) (3 : Fin (2 ^ 6)) (10 : Fin (2 ^ 6))

theorem mass_contractionWitness4 : mass contractionWitness4 = 0 := by
  exact mass_fourSign _ _ _ _

theorem mass_contractionWitness6 : mass contractionWitness6 = 0 := by
  exact mass_fourSign _ _ _ _

theorem contractionWitness4_norm : ‖contractionWitness4‖ = 1 := by
  unfold contractionWitness4
  apply fourSign_norm_eq_one <;> norm_num [Fin.ext_iff]

theorem contractionWitness6_norm : ‖contractionWitness6‖ = 1 := by
  unfold contractionWitness6
  apply fourSign_norm_eq_one <;> norm_num [Fin.ext_iff]

theorem contractionWitness4_ne_zero : contractionWitness4 ≠ 0 := by
  apply norm_pos_iff.mp
  rw [contractionWitness4_norm]
  norm_num

theorem contractionWitness6_ne_zero : contractionWitness6 ≠ 0 := by
  apply norm_pos_iff.mp
  rw [contractionWitness6_norm]
  norm_num

@[simp] theorem contractionWitness4_at_two : contractionWitness4 (2 : Fin (2 ^ 4)) = 0 := by
  norm_num [contractionWitness4, fourSign, Pi.single_apply, Fin.ext_iff]

@[simp] theorem contractionWitness6_at_two : contractionWitness6 (2 : Fin (2 ^ 6)) = 0 := by
  norm_num [contractionWitness6, fourSign, Pi.single_apply, Fin.ext_iff]

/-- Small closed preimage computations, proved through A's specifications. -/
lemma evenPreimage_four_two : evenPreimage 4 (2 : Fin (2 ^ 4)) = (4 : Fin (2 ^ (4 + 1))) := by
  apply Fin.ext
  norm_num [evenPreimage]

lemma oddPreimage_four_two : oddPreimage 4 (2 : Fin (2 ^ 4)) = (1 : Fin (2 ^ (4 + 1))) := by
  symm
  apply preimage_unique_of_odd
  · norm_num [Nat.odd_iff]
  · norm_num [acceleratedStep, Nat.even_iff]

lemma evenPreimage_six_two : evenPreimage 6 (2 : Fin (2 ^ 6)) = (4 : Fin (2 ^ (6 + 1))) := by
  apply Fin.ext
  norm_num [evenPreimage]

lemma oddPreimage_six_two : oddPreimage 6 (2 : Fin (2 ^ 6)) = (1 : Fin (2 ^ (6 + 1))) := by
  symm
  apply preimage_unique_of_odd
  · norm_num [Nat.odd_iff]
  · norm_num [acceleratedStep, Nat.even_iff]

/-- At output state `2`, the even preimage reduces to `4` and the odd
preimage `1` reduces to `1`; hence the witness has image `1`, not `0`. -/
theorem truncTransfer_contractionWitness4_at_two :
    truncTransfer 4 contractionWitness4 (2 : Fin (2 ^ 4)) = 1 := by
  rw [truncTransfer_apply, evenPreimage_four_two, oddPreimage_four_two]
  norm_num [residue, contractionWitness4, fourSign, Pi.single_apply, Fin.ext_iff]

/-- The analogous evaluation for `K = 6`. -/
theorem truncTransfer_contractionWitness6_at_two :
    truncTransfer 6 contractionWitness6 (2 : Fin (2 ^ 6)) = 1 := by
  rw [truncTransfer_apply, evenPreimage_six_two, oddPreimage_six_two]
  norm_num [residue, contractionWitness6, fourSign, Pi.single_apply, Fin.ext_iff]

/-- REFUTED at `K = 4`: identity and every-vector stationarity. -/
theorem contractionWitness4_not_stationary :
    truncTransfer 4 contractionWitness4 ≠ contractionWitness4 := by
  intro h
  have h2 := congrFun h (2 : Fin (2 ^ 4))
  rw [truncTransfer_contractionWitness4_at_two, contractionWitness4_at_two] at h2
  norm_num at h2

/-- REFUTED at `K = 6`: identity and every-vector stationarity. -/
theorem contractionWitness6_not_stationary :
    truncTransfer 6 contractionWitness6 ≠ contractionWitness6 := by
  intro h
  have h2 := congrFun h (2 : Fin (2 ^ 6))
  rw [truncTransfer_contractionWitness6_at_two, contractionWitness6_at_two] at h2
  norm_num at h2

theorem truncTransfer4_ne_id : truncTransfer 4 ≠ id :=
  ne_id_of_not_stationary contractionWitness4_not_stationary

theorem truncTransfer6_ne_id : truncTransfer 6 ≠ id :=
  ne_id_of_not_stationary contractionWitness6_not_stationary

theorem truncTransfer_contractionWitness4_norm :
    ‖truncTransfer 4 contractionWitness4‖ = 1 := by
  apply le_antisymm
  · exact (truncTransfer_norm_le 4 contractionWitness4).trans_eq contractionWitness4_norm
  · have h := norm_le_pi_norm (truncTransfer 4 contractionWitness4) (2 : Fin (2 ^ 4))
    rw [truncTransfer_contractionWitness4_at_two] at h
    norm_num at h
    exact h

theorem truncTransfer_contractionWitness6_norm :
    ‖truncTransfer 6 contractionWitness6‖ = 1 := by
  apply le_antisymm
  · exact (truncTransfer_norm_le 6 contractionWitness6).trans_eq contractionWitness6_norm
  · have h := norm_le_pi_norm (truncTransfer 6 contractionWitness6) (2 : Fin (2 ^ 6))
    rw [truncTransfer_contractionWitness6_at_two] at h
    norm_num at h
    exact h

/-- REFUTED at `K = 4`: every one-step sup-norm contraction factor `c < 1`
on nonzero mean-zero vectors. This is compatible with exact later mixing. -/
theorem no_meanZero_one_step_contraction_4 {c : ℝ} (hc : c < 1) :
    mass contractionWitness4 = 0 ∧ contractionWitness4 ≠ 0 ∧
      ¬ ‖truncTransfer 4 contractionWitness4‖ ≤ c * ‖contractionWitness4‖ := by
  refine ⟨mass_contractionWitness4, contractionWitness4_ne_zero, ?_⟩
  intro hle
  rw [truncTransfer_contractionWitness4_norm, contractionWitness4_norm] at hle
  norm_num at hle
  linarith

/-- REFUTED at `K = 6`: every one-step sup-norm contraction factor `c < 1`
on nonzero mean-zero vectors. This is compatible with exact later mixing. -/
theorem no_meanZero_one_step_contraction_6 {c : ℝ} (hc : c < 1) :
    mass contractionWitness6 = 0 ∧ contractionWitness6 ≠ 0 ∧
      ¬ ‖truncTransfer 6 contractionWitness6‖ ≤ c * ‖contractionWitness6‖ := by
  refine ⟨mass_contractionWitness6, contractionWitness6_ne_zero, ?_⟩
  intro hle
  rw [truncTransfer_contractionWitness6_norm, contractionWitness6_norm] at hle
  norm_num at hle
  linarith

end CollatzTransferOperator


/-!
Component D: exact expected odd count under the uniform residue distribution.

Integration prerequisites in namespace `CollatzTransferOperator`:
`acceleratedStep`, `acceleratedOrbit`, `cycleOdds`, and `cycleOdds_zero`,
with the canonical definitions. This component owns `cycleCorrection` and all
other declarations below.
The file header owns the sole `Mathlib` import and `warningAsError`.

No finite enumeration is used.  The proof pairs residues `n` and `2^k+n`.
Their first `k` affine data agree, while their time-`k` orbit values differ by
`3^(cycleOdds n k)`, which is odd.  Hence exactly one member of each pair has
an odd next input.
-/

namespace CollatzTransferOperator

open scoped BigOperators

/-- The natural additive correction in the exact affine orbit equation. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if Even (acceleratedOrbit n k) then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

private theorem expectedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

private theorem expectedOrbit_succ_apply (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

/-- Exact doubling equation for an even accelerated step. -/
private theorem expected_two_mul_step_of_even {n : ℕ} (h : Even n) :
    2 * acceleratedStep n = n := by
  have hdiv : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp h)
  simp only [acceleratedStep, h, ↓reduceIte]
  exact Nat.mul_div_cancel' hdiv

/-- Exact doubling equation for an odd accelerated step. -/
private theorem expected_two_mul_step_of_odd {n : ℕ} (h : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  have hn : ¬ Even n := Nat.not_even_iff_odd.mpr h
  have hmod : n % 2 ≠ 0 := fun hm => hn (Nat.even_iff.mpr hm)
  have hdiv : 2 ∣ 3 * n + 1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    omega
  simp only [acceleratedStep, hn, ↓reduceIte]
  exact Nat.mul_div_cancel' hdiv

/-- The exact affine equation over the naturals. -/
private theorem expected_affine_orbit (n : ℕ) :
    ∀ k : ℕ, 2 ^ k * acceleratedOrbit n k =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  intro k
  induction k with
  | zero => simp [acceleratedOrbit]
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [expectedOrbit_succ]
        simp only [cycleOdds, cycleCorrection, h, ↓reduceIte, add_zero]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * acceleratedOrbit n k := by
            rw [expected_two_mul_step_of_even h]
          _ = 3 ^ (cycleOdds n k) * n + cycleCorrection n k := ih
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        rw [expectedOrbit_succ]
        simp only [cycleOdds, cycleCorrection, h, ↓reduceIte]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * (3 * acceleratedOrbit n k + 1) := by
            rw [expected_two_mul_step_of_odd ho]
          _ = 3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ (cycleOdds n k) * n + cycleCorrection n k) +
              2 ^ k := by rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
              (3 * cycleCorrection n k + 2 ^ k) := by ring

/-- An accelerated step lowers a congruence modulo `2*M` to one modulo `M`. -/
private theorem expected_step_modEq {n m M : ℕ}
    (h : n ≡ m [MOD 2 * M]) :
    acceleratedStep n ≡ acceleratedStep m [MOD M] := by
  have hpar : n % 2 = m % 2 := h.of_mul_right M
  by_cases hn : n % 2 = 0
  · have hm : m % 2 = 0 := hpar ▸ hn
    have hnEven : Even n := Nat.even_iff.mpr hn
    have hmEven : Even m := Nat.even_iff.mpr hm
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hnEven, hmEven,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h
  · have hm : m % 2 ≠ 0 := by simpa [hpar] using hn
    have hnOdd : ¬ Even n := fun he => hn (Nat.even_iff.mp he)
    have hmOdd : ¬ Even m := fun he => hm (Nat.even_iff.mp he)
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hnOdd, hmOdd,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h.mul_left 3 |>.add_right 1

/-- Congruence modulo `2^(k+1)` controls the orbit parity at time `k`. -/
private theorem expected_orbit_modEq_two {n m k : ℕ}
    (h : n ≡ m [MOD 2 ^ (k + 1)]) :
    acceleratedOrbit n k ≡ acceleratedOrbit m k [MOD 2] := by
  induction k generalizing n m with
  | zero => simpa [acceleratedOrbit] using h
  | succ k ih =>
      have hmod : n ≡ m [MOD 2 * 2 ^ (k + 1)] := by
        simpa [pow_succ, Nat.mul_comm] using h
      have hstep : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ (k + 1)] :=
        expected_step_modEq hmod
      simpa only [expectedOrbit_succ_apply] using ih hstep

/-- Congruent inputs have the same odd count and correction. -/
private theorem expected_affine_data_eq_of_modEq {n m k : ℕ}
    (h : n ≡ m [MOD 2 ^ k]) :
    cycleOdds n k = cycleOdds m k ∧
      cycleCorrection n k = cycleCorrection m k := by
  induction k generalizing n m with
  | zero => simp
  | succ k ih =>
      have hk : n ≡ m [MOD 2 ^ k] := by
        apply Nat.ModEq.of_mul_right 2
        simpa [pow_succ] using h
      have hdata := ih hk
      have horbit : acceleratedOrbit n k ≡ acceleratedOrbit m k [MOD 2] :=
        expected_orbit_modEq_two h
      have hpar : Even (acceleratedOrbit n k) ↔ Even (acceleratedOrbit m k) := by
        simp only [Nat.even_iff]
        rw [horbit]
      by_cases hn : Even (acceleratedOrbit n k)
      · have hm : Even (acceleratedOrbit m k) := hpar.mp hn
        simp [cycleOdds, cycleCorrection, hn, hm, hdata.1, hdata.2]
      · have hm : ¬ Even (acceleratedOrbit m k) := fun hm => hn (hpar.mpr hm)
        simp [cycleOdds, cycleCorrection, hn, hm, hdata.1, hdata.2]

/-- Adding `2^k` changes the time-`k` orbit by an odd power of three. -/
private theorem expected_orbit_add_pow_two (n k : ℕ) :
    acceleratedOrbit (2 ^ k + n) k =
      acceleratedOrbit n k + 3 ^ (cycleOdds n k) := by
  have hmod : n ≡ 2 ^ k + n [MOD 2 ^ k] := Nat.add_modEq_left.symm
  have hdata := expected_affine_data_eq_of_modEq hmod
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
  rw [Nat.mul_add, expected_affine_orbit, expected_affine_orbit,
    ← hdata.1, ← hdata.2]
  ring

/-- The paired residues contribute exactly one odd input at time `k`. -/
private theorem expected_cycleOdds_pair (n k : ℕ) :
    cycleOdds n (k + 1) + cycleOdds (2 ^ k + n) (k + 1) =
      2 * cycleOdds n k + 1 := by
  have hmod : n ≡ 2 ^ k + n [MOD 2 ^ k] := Nat.add_modEq_left.symm
  have hdata := expected_affine_data_eq_of_modEq hmod
  have hshift := expected_orbit_add_pow_two n k
  have hodd : Odd (3 ^ (cycleOdds n k)) := Odd.pow (by norm_num)
  by_cases hn : Even (acceleratedOrbit n k)
  · have hmOdd : Odd (acceleratedOrbit (2 ^ k + n) k) := by
      rw [hshift]
      exact hn.add_odd hodd
    have hm : ¬ Even (acceleratedOrbit (2 ^ k + n) k) :=
      Nat.not_even_iff_odd.mpr hmOdd
    simp only [cycleOdds, hn, hm, ↓reduceIte, add_zero, hdata.1]
    omega
  · have hnOdd : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp hn
    have hm : Even (acceleratedOrbit (2 ^ k + n) k) := by
      rw [hshift]
      exact hnOdd.add_odd hodd
    simp only [cycleOdds, hn, hm, ↓reduceIte, add_zero, hdata.1]
    omega

/-- Total number of odd inputs over all length-`k` residue classes. -/
def expectedTotalOdds (k : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (2 ^ k), cycleOdds n k

/-- Splitting residues into two halves gives the exact total recurrence. -/
theorem expectedTotalOdds_succ (k : ℕ) :
    expectedTotalOdds (k + 1) = 2 * expectedTotalOdds k + 2 ^ k := by
  unfold expectedTotalOdds
  calc
    (∑ n ∈ Finset.range (2 ^ (k + 1)), cycleOdds n (k + 1)) =
        (∑ n ∈ Finset.range (2 ^ k), cycleOdds n (k + 1)) +
          ∑ n ∈ Finset.range (2 ^ k), cycleOdds (2 ^ k + n) (k + 1) := by
      rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
    _ = ∑ n ∈ Finset.range (2 ^ k),
          (cycleOdds n (k + 1) + cycleOdds (2 ^ k + n) (k + 1)) :=
      Finset.sum_add_distrib.symm
    _ = ∑ n ∈ Finset.range (2 ^ k), (2 * cycleOdds n k + 1) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact expected_cycleOdds_pair n k
    _ = 2 * (∑ n ∈ Finset.range (2 ^ k), cycleOdds n k) + 2 ^ k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp

/-- Exact natural-number form of the uniform first moment. -/
theorem expected_two_mul_totalOdds (k : ℕ) :
    2 * expectedTotalOdds k = k * 2 ^ k := by
  induction k with
  | zero => simp [expectedTotalOdds]
  | succ k ih =>
      rw [expectedTotalOdds_succ]
      calc
        2 * (2 * expectedTotalOdds k + 2 ^ k) =
            2 * (2 * expectedTotalOdds k) + 2 * 2 ^ k := by ring
        _ = 2 * (k * 2 ^ k) + 2 * 2 ^ k := by rw [ih]
        _ = (k + 1) * 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- The same first-moment identity after summing over `Fin (2^k)` in `ℚ`. -/
theorem expected_two_mul_sum_cycleOdds (k : ℕ) :
    2 * (∑ n : Fin (2 ^ k), (cycleOdds n.val k : ℚ)) =
      (k : ℚ) * 2 ^ k := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => (cycleOdds n k : ℚ)) (2 ^ k)]
  have h := expected_two_mul_totalOdds k
  unfold expectedTotalOdds at h
  exact_mod_cast h

/-- Under uniform `n : Fin (2^k)`, the expected odd count is exactly `k/2`. -/
theorem expected_cycleOdds_eq_half (k : ℕ) :
    (∑ n : Fin (2 ^ k), (cycleOdds n.val k : ℚ)) / (2 ^ k : ℚ) =
      (k : ℚ) / 2 := by
  apply (div_eq_div_iff (pow_ne_zero k (by norm_num : (2 : ℚ) ≠ 0))
    (by norm_num : (2 : ℚ) ≠ 0)).2
  calc
    (∑ n : Fin (2 ^ k), (cycleOdds n.val k : ℚ)) * 2 =
        2 * ∑ n : Fin (2 ^ k), (cycleOdds n.val k : ℚ) := by ring
    _ = (k : ℚ) * 2 ^ k := expected_two_mul_sum_cycleOdds k

/-- Multiplicative form of `expected_cycleOdds_eq_half`. -/
theorem expected_cycleOdds_eq_half_mul (k : ℕ) :
    (1 / (2 ^ k : ℚ)) * ∑ n : Fin (2 ^ k), (cycleOdds n.val k : ℚ) =
      (k : ℚ) / 2 := by
  simpa only [one_div, inv_mul_eq_div] using expected_cycleOdds_eq_half k

end CollatzTransferOperator


namespace CollatzTransferOperator

/-- The canonical length-`K` binary representative of a natural number whose
binary size is at most `K`.  No remainder operation is needed: `Nat.size_le`
is exactly the required strict bound. -/
def finiteSupport (K n : ℕ) (hK : Nat.size n ≤ K) : Fin (2 ^ K) :=
  ⟨n, Nat.size_le.mp hK⟩

/-- The strict bound behind `finiteSupport`, exposed separately for integration. -/
theorem finiteSupport_bound {K n : ℕ} (hK : Nat.size n ≤ K) : n < 2 ^ K :=
  Nat.size_le.mp hK

@[simp] theorem finiteSupport_val (K n : ℕ) (hK : Nat.size n ≤ K) :
    (finiteSupport K n hK).val = n :=
  rfl

/-- The canonical representative agrees with reduction modulo `2 ^ K`. -/
theorem finiteSupport_val_eq_mod (K n : ℕ) (hK : Nat.size n ≤ K) :
    (finiteSupport K n hK).val = n % 2 ^ K := by
  rw [finiteSupport_val, Nat.mod_eq_of_lt (finiteSupport_bound hK)]

/-- Every bit at or above the binary size vanishes.  This is stronger than the
requested statement, which needs only positions below `K`. -/
theorem finiteSupport_testBit (K n : ℕ) (hK : Nat.size n ≤ K)
    {i : ℕ} (hi : Nat.size n ≤ i) :
    (finiteSupport K n hK).val.testBit i = false := by
  exact Nat.testBit_eq_false_of_lt (Nat.size_le.mp hi)

/-- A `Fin` representative with underlying value `n` is necessarily the
canonical one. -/
theorem finiteSupport_unique (K n : ℕ) (hK : Nat.size n ≤ K)
    {x : Fin (2 ^ K)} (hx : x.val = n) :
    x = finiteSupport K n hK := by
  apply Fin.ext
  simpa only [finiteSupport_val] using hx

/-- Packaged finite-support statement.  Positivity is included exactly as in
the interface, although the construction and all three properties also hold
without it. -/
theorem finiteSupport_exists_unique {K n : ℕ} (_hn : 0 < n)
    (hK : Nat.size n ≤ K) :
    ∃! x : Fin (2 ^ K),
      x.val = n ∧
        ∀ i : ℕ, Nat.size n ≤ i → i < K → x.val.testBit i = false := by
  refine ⟨finiteSupport K n hK, ⟨rfl, ?_⟩, ?_⟩
  · intro i hi _hiK
    exact finiteSupport_testBit K n hK hi
  · intro y hy
    exact finiteSupport_unique K n hK hy.1

end CollatzTransferOperator


namespace CollatzTransferOperator

/-- Append after both `00_Canonical.inc.lean` and `FiniteSupport.inc.lean`.
Under the size hypothesis, the direct representative is the canonical residue. -/
theorem finiteSupport_eq_residue (K n : ℕ) (hK : Nat.size n ≤ K) :
    finiteSupport K n hK = residue K n := by
  apply Fin.ext
  rw [finiteSupport_val_eq_mod, residue_val]

end CollatzTransferOperator



namespace CollatzTransferOperator

#print axioms acceleratedStep
#print axioms acceleratedOrbit
#print axioms cycleOdds
#print axioms Obs
#print axioms residue
#print axioms stepResidue
#print axioms acceleratedOrbit_succ
#print axioms acceleratedStep_of_even
#print axioms acceleratedStep_of_odd
#print axioms coprime_three_two_pow_succ
#print axioms coprimeMulMod
#print axioms coprimeMulMod_spec
#print axioms coprimeMulMod_lt
#print axioms coprimeMulMod_unique
#print axioms evenPreimage
#print axioms oddPreimage
#print axioms evenPreimage_even
#print axioms acceleratedStep_evenPreimage
#print axioms evenPreimage_mod
#print axioms oddPreimage_numerator_modEq
#print axioms oddPreimage_unique_modEq
#print axioms oddPreimage_odd
#print axioms oddPreimage_mod
#print axioms evenPreimage_ne_oddPreimage
#print axioms acceleratedStep_modEq_of_modEq_two_mul
#print axioms modEq_two_pow_succ_of_acceleratedStep_modEq
#print axioms acceleratedStep_mod_of_modEq
#print axioms acceleratedStep_mod_reduce
#print axioms preimage_unique_of_even
#print axioms preimage_unique_of_odd
#print axioms exists_unique_even_preimage
#print axioms exists_unique_odd_preimage
#print axioms preimage_eq_even_or_odd
#print axioms preimage_iff
#print axioms twoPreimagePair
#print axioms koopmanOf
#print axioms transferOfPreimages
#print axioms twoPreimagePair_bijective
#print axioms sum_duality_of_twoPreimages
#print axioms transferOfPreimages_koopmanOf
#print axioms transferOfPreimages_uniform_measure_invariant
#print axioms koopmanOp
#print axioms transferOp
#print axioms stepResidue_evenPreimage
#print axioms stepResidue_oddPreimage
#print axioms koopman_transfer_duality_of_preimages
#print axioms koopman_transfer_duality
#print axioms uniform_measure_invariant
#print axioms transferOp_koopmanOp
#print axioms periodicExtend
#print axioms truncMatrix
#print axioms truncTransfer
#print axioms truncTransfer_eq_transfer_periodic
#print axioms truncTransfer_iterate
#print axioms uniformMatrix
#print axioms mass
#print axioms uniformProb
#print axioms uniformMatrix_mulVec
#print axioms iterate_stationary
#print axioms truncNatMatrix
#print axioms natOnesMatrix
#print axioms natTruncTransfer
#print axioms natTruncTransfer_eq_mulVec
#print axioms natTruncTransfer_iterate
#print axioms natTruncTransfer_basis_four
#print axioms truncNatMatrix_pow_of_basis
#print axioms ratNatMatrix
#print axioms truncMatrix_eq_smul_ratNat
#print axioms matrix_smul_pow
#print axioms truncNatMatrix_pow_four
#print axioms truncMatrix_pow_four
#print axioms natTruncTransfer_basis_six_row_0
#print axioms natTruncTransfer_basis_six_row_1
#print axioms natTruncTransfer_basis_six_row_2
#print axioms natTruncTransfer_basis_six_row_3
#print axioms natTruncTransfer_basis_six_row_4
#print axioms natTruncTransfer_basis_six_row_5
#print axioms natTruncTransfer_basis_six_row_6
#print axioms natTruncTransfer_basis_six_row_7
#print axioms natTruncTransfer_basis_six_row_8
#print axioms natTruncTransfer_basis_six_row_9
#print axioms natTruncTransfer_basis_six_row_10
#print axioms natTruncTransfer_basis_six_row_11
#print axioms natTruncTransfer_basis_six_row_12
#print axioms natTruncTransfer_basis_six_row_13
#print axioms natTruncTransfer_basis_six_row_14
#print axioms natTruncTransfer_basis_six_row_15
#print axioms natTruncTransfer_basis_six_row_16
#print axioms natTruncTransfer_basis_six_row_17
#print axioms natTruncTransfer_basis_six_row_18
#print axioms natTruncTransfer_basis_six_row_19
#print axioms natTruncTransfer_basis_six_row_20
#print axioms natTruncTransfer_basis_six_row_21
#print axioms natTruncTransfer_basis_six_row_22
#print axioms natTruncTransfer_basis_six_row_23
#print axioms natTruncTransfer_basis_six_row_24
#print axioms natTruncTransfer_basis_six_row_25
#print axioms natTruncTransfer_basis_six_row_26
#print axioms natTruncTransfer_basis_six_row_27
#print axioms natTruncTransfer_basis_six_row_28
#print axioms natTruncTransfer_basis_six_row_29
#print axioms natTruncTransfer_basis_six_row_30
#print axioms natTruncTransfer_basis_six_row_31
#print axioms natTruncTransfer_basis_six_row_32
#print axioms natTruncTransfer_basis_six_row_33
#print axioms natTruncTransfer_basis_six_row_34
#print axioms natTruncTransfer_basis_six_row_35
#print axioms natTruncTransfer_basis_six_row_36
#print axioms natTruncTransfer_basis_six_row_37
#print axioms natTruncTransfer_basis_six_row_38
#print axioms natTruncTransfer_basis_six_row_39
#print axioms natTruncTransfer_basis_six_row_40
#print axioms natTruncTransfer_basis_six_row_41
#print axioms natTruncTransfer_basis_six_row_42
#print axioms natTruncTransfer_basis_six_row_43
#print axioms natTruncTransfer_basis_six_row_44
#print axioms natTruncTransfer_basis_six_row_45
#print axioms natTruncTransfer_basis_six_row_46
#print axioms natTruncTransfer_basis_six_row_47
#print axioms natTruncTransfer_basis_six_row_48
#print axioms natTruncTransfer_basis_six_row_49
#print axioms natTruncTransfer_basis_six_row_50
#print axioms natTruncTransfer_basis_six_row_51
#print axioms natTruncTransfer_basis_six_row_52
#print axioms natTruncTransfer_basis_six_row_53
#print axioms natTruncTransfer_basis_six_row_54
#print axioms natTruncTransfer_basis_six_row_55
#print axioms natTruncTransfer_basis_six_row_56
#print axioms natTruncTransfer_basis_six_row_57
#print axioms natTruncTransfer_basis_six_row_58
#print axioms natTruncTransfer_basis_six_row_59
#print axioms natTruncTransfer_basis_six_row_60
#print axioms natTruncTransfer_basis_six_row_61
#print axioms natTruncTransfer_basis_six_row_62
#print axioms natTruncTransfer_basis_six_row_63
#print axioms natTruncTransfer_basis_six
#print axioms truncNatMatrix_pow_six
#print axioms truncMatrix_pow_six
#print axioms truncTransfer_basis_three_at_two
#print axioms truncMatrix_pow_three_ne_uniform_four
#print axioms truncTransfer_basis_five_at_two
#print axioms truncMatrix_pow_five_ne_uniform_six
#print axioms truncTransfer_pow_uniform_four
#print axioms truncTransfer_pow_uniform_six
#print axioms stationary_uniform_four
#print axioms stationary_uniform_six
#print axioms meanZero_vanishes_four
#print axioms meanZero_vanishes_six
#print axioms uniform
#print axioms extendedEquiv
#print axioms mass_periodicExtend
#print axioms mass_transferOp
#print axioms mass_truncTransfer
#print axioms truncTransfer_nonneg
#print axioms truncTransfer_pos
#print axioms uniform_stationary_truncTransfer
#print axioms truncTransfer_norm_le
#print axioms ne_id_of_not_stationary
#print axioms evenPreimage_one_zero
#print axioms oddPreimage_one_zero
#print axioms truncTransfer_one_delta_at_zero
#print axioms truncTransfer_one_delta_not_stationary
#print axioms truncTransfer_one_ne_id
#print axioms fourSign
#print axioms mass_fourSign
#print axioms fourSign_norm_eq_one
#print axioms contractionWitness4
#print axioms contractionWitness6
#print axioms mass_contractionWitness4
#print axioms mass_contractionWitness6
#print axioms contractionWitness4_norm
#print axioms contractionWitness6_norm
#print axioms contractionWitness4_ne_zero
#print axioms contractionWitness6_ne_zero
#print axioms evenPreimage_four_two
#print axioms oddPreimage_four_two
#print axioms evenPreimage_six_two
#print axioms oddPreimage_six_two
#print axioms truncTransfer_contractionWitness4_at_two
#print axioms truncTransfer_contractionWitness6_at_two
#print axioms contractionWitness4_not_stationary
#print axioms contractionWitness6_not_stationary
#print axioms truncTransfer4_ne_id
#print axioms truncTransfer6_ne_id
#print axioms truncTransfer_contractionWitness4_norm
#print axioms truncTransfer_contractionWitness6_norm
#print axioms no_meanZero_one_step_contraction_4
#print axioms no_meanZero_one_step_contraction_6
#print axioms cycleCorrection
#print axioms expectedOrbit_succ
#print axioms expectedOrbit_succ_apply
#print axioms expected_two_mul_step_of_even
#print axioms expected_two_mul_step_of_odd
#print axioms expected_affine_orbit
#print axioms expected_step_modEq
#print axioms expected_orbit_modEq_two
#print axioms expected_affine_data_eq_of_modEq
#print axioms expected_orbit_add_pow_two
#print axioms expected_cycleOdds_pair
#print axioms expectedTotalOdds
#print axioms expectedTotalOdds_succ
#print axioms expected_two_mul_totalOdds
#print axioms expected_two_mul_sum_cycleOdds
#print axioms expected_cycleOdds_eq_half
#print axioms expected_cycleOdds_eq_half_mul
#print axioms finiteSupport
#print axioms finiteSupport_bound
#print axioms finiteSupport_val_eq_mod
#print axioms finiteSupport_testBit
#print axioms finiteSupport_unique
#print axioms finiteSupport_exists_unique
#print axioms finiteSupport_eq_residue

end CollatzTransferOperator
