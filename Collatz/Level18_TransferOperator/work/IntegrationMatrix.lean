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
