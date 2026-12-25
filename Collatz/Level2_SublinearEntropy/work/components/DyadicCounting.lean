import Mathlib

/-!
# Exact parity-prefix counts on dyadic blocks

This autonomous file proves the finite Terras encoding and its weighted
counting consequences.  It makes no global Collatz claim.  In particular,
the interval `Ico (2^k) (2^(k+1))` has cardinality `2^k`, and exactly
`Nat.choose k j` of its elements have `j` odd entries in their length-`k`
accelerated parity prefix.  The statements include `k = 0` and every `j`.

For the Level 2 application, the critical odd-step fraction is
`c_theta = (1-theta)*log 2/log 3`.  When `theta > thetaKorec`, one has
`c_theta < 1/2`; the no-descent event therefore lies in the **upper** odd-count
tail `j ≥ c_theta*k`, where binary entropy is increasing below `1/2`.
The real-threshold wrappers below preserve this convention exactly.
-/

namespace CollatzSublinearEntropy

open scoped BigOperators

/-- The Terras--Lagarias accelerated map: an odd step is immediately halved. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The first `k` bits of the accelerated parity vector. -/
def parityPrefix (k n : ℕ) : Fin k → Bool :=
  fun j => oddBit (acceleratedStep^[j.val] n)

/-- Number of odd entries among the first `k` accelerated iterates. -/
def oddCount (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if oddBit (acceleratedStep^[i] n) = true then 1 else 0

/-- The positions of odd entries in a finite accelerated parity prefix. -/
def prefixSupport (k n : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => parityPrefix k n i = true)

/-- The dyadic block used in the Korec estimate. -/
def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

@[simp] lemma oddCount_zero (n : ℕ) : oddCount n 0 = 0 := by
  simp [oddCount]

lemma oddCount_succ (n k : ℕ) :
    oddCount n (k + 1) = oddCount n k +
      (if oddBit (acceleratedStep^[k] n) = true then 1 else 0) := by
  unfold oddCount
  rw [Finset.sum_range_succ]

@[simp] lemma oddBit_eq_decide (n : ℕ) :
    oddBit n = decide (n % 2 = 1) := rfl

@[simp] lemma parityPrefix_zero (n : ℕ) :
    parityPrefix 0 n = Fin.elim0 := by
  funext j
  exact Fin.elim0 j

lemma parityPrefix_apply_zero (k n : ℕ) :
    parityPrefix (k + 1) n 0 = oddBit n := by
  simp [parityPrefix]

lemma parityPrefix_apply_succ (k n : ℕ) (j : Fin k) :
    parityPrefix (k + 1) n j.succ = parityPrefix k (acceleratedStep n) j := by
  simp [parityPrefix, Function.iterate_succ_apply]

lemma parityPrefix_succ (k n : ℕ) :
    parityPrefix (k + 1) n =
      Fin.cons (oddBit n) (parityPrefix k (acceleratedStep n)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [parityPrefix_apply_zero]
  · simp [parityPrefix_apply_succ]

/-- The accelerated step descends a congruence modulo `2*M` to one modulo `M`. -/
lemma acceleratedStep_modEq_of_modEq_two_mul {n m M : ℕ}
    (h : n ≡ m [MOD 2 * M]) :
    acceleratedStep n ≡ acceleratedStep m [MOD M] := by
  have hpar : n % 2 = m % 2 := h.of_mul_right M
  by_cases hn : n % 2 = 0
  · have hm : m % 2 = 0 := hpar ▸ hn
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hn),
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hm)] using h
  · have hm : m % 2 ≠ 0 := by simpa [hpar] using hn
    have hn1 : n % 2 = 1 := by omega
    have hm1 : m % 2 = 1 := by omega
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h.mul_left 3 |>.add_right 1

/-- Equality of the input parity and of the accelerated steps modulo `2^k`
lifts to equality of the inputs modulo `2^(k+1)`. -/
lemma modEq_two_pow_succ_of_acceleratedStep_modEq {n m k : ℕ}
    (hpar : n % 2 = m % 2)
    (h : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k]) :
    n ≡ m [MOD 2 ^ (k + 1)] := by
  have hcop23 : Nat.Coprime 2 3 := by norm_num [Nat.Coprime]
  have hcop : Nat.Coprime (2 * 2 ^ k) 3 :=
    hcop23.mul_left (hcop23.pow_left k)
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  by_cases hn : n % 2 = 0
  · have hm : m % 2 = 0 := hpar ▸ hn
    have h' := h.mul_left' 2
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hn),
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hm)] using h'
  · have hm : m % 2 ≠ 0 := by simpa [hpar] using hn
    have hn1 : n % 2 = 1 := by omega
    have hm1 : m % 2 = 1 := by omega
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    have h' := h.mul_left' 2
    have h3 : 3 * n + 1 ≡ 3 * m + 1 [MOD 2 * 2 ^ k] := by
      simpa [acceleratedStep, hn, hm,
        Nat.two_mul_div_two_of_even hnEven,
        Nat.two_mul_div_two_of_even hmEven] using h'
    exact Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 h3)

/-- Reducing modulo `2^k` does not change the first `k` parity bits. -/
lemma parityPrefix_mod (k n : ℕ) :
    parityPrefix k (n % 2 ^ k) = parityPrefix k n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      have hmod : n % 2 ^ (k + 1) ≡ n [MOD 2 ^ (k + 1)] :=
        Nat.mod_modEq n (2 ^ (k + 1))
      have hmod' : n % 2 ^ (k + 1) ≡ n [MOD 2 * 2 ^ k] := by
        simpa [Nat.pow_succ, Nat.mul_comm] using hmod
      have hstep : acceleratedStep (n % 2 ^ (k + 1)) ≡
          acceleratedStep n [MOD 2 ^ k] :=
        acceleratedStep_modEq_of_modEq_two_mul hmod'
      have htail : parityPrefix k (acceleratedStep (n % 2 ^ (k + 1))) =
          parityPrefix k (acceleratedStep n) := by
        rw [← ih (acceleratedStep (n % 2 ^ (k + 1))),
          ← ih (acceleratedStep n)]
        exact congrArg (parityPrefix k) hstep
      have hpar : (n % 2 ^ (k + 1)) % 2 = n % 2 :=
        hmod'.of_mul_right (2 ^ k)
      rw [parityPrefix_succ, parityPrefix_succ, htail]
      simp [oddBit, hpar]

lemma parityPrefix_eq_of_modEq {k n m : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    parityPrefix k n = parityPrefix k m := by
  rw [← parityPrefix_mod k n, ← parityPrefix_mod k m]
  exact congrArg (parityPrefix k) h

/-- On `0, ..., 2^k-1`, the accelerated parity prefix is injective. -/
lemma parityPrefix_fin_injective (k : ℕ) :
    Function.Injective (fun n : Fin (2 ^ k) => parityPrefix k n.val) := by
  induction k with
  | zero =>
      intro a b _
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      simp only [Nat.pow_zero] at ha hb
      omega
  | succ k ih =>
      intro a b hab
      apply Fin.ext
      have hheadBool : oddBit a.val = oddBit b.val := by
        have h := congrFun hab 0
        simpa [parityPrefix_apply_zero] using h
      have hpar : a.val % 2 = b.val % 2 := by
        have h := decide_eq_decide.mp hheadBool
        have ha := Nat.mod_two_eq_zero_or_one a.val
        have hb := Nat.mod_two_eq_zero_or_one b.val
        omega
      have htail : parityPrefix k (acceleratedStep a.val) =
          parityPrefix k (acceleratedStep b.val) := by
        funext j
        have h := congrFun hab j.succ
        simpa [parityPrefix_apply_succ] using h
      have htailMod : parityPrefix k (acceleratedStep a.val % 2 ^ k) =
          parityPrefix k (acceleratedStep b.val % 2 ^ k) := by
        simpa only [parityPrefix_mod] using htail
      let a' : Fin (2 ^ k) :=
        ⟨acceleratedStep a.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      let b' : Fin (2 ^ k) :=
        ⟨acceleratedStep b.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      have ha'b' : a' = b' := ih htailMod
      have hstep : acceleratedStep a.val ≡ acceleratedStep b.val [MOD 2 ^ k] :=
        congrArg Fin.val ha'b'
      have hmod : a.val ≡ b.val [MOD 2 ^ (k + 1)] :=
        modEq_two_pow_succ_of_acceleratedStep_modEq hpar hstep
      exact hmod.eq_of_lt_of_lt a.isLt b.isLt

/-- Equality of length-`k` parity prefixes is congruence modulo `2^k`. -/
lemma parityPrefix_eq_iff_modEq {k n m : ℕ} :
    parityPrefix k n = parityPrefix k m ↔ n ≡ m [MOD 2 ^ k] := by
  constructor
  · intro h
    let a : Fin (2 ^ k) := ⟨n % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let b : Fin (2 ^ k) := ⟨m % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    have hab : a = b := by
      apply parityPrefix_fin_injective k
      simpa only [a, b, parityPrefix_mod] using h
    exact congrArg Fin.val hab
  · exact parityPrefix_eq_of_modEq

lemma parityPrefix_fin_bijective (k : ℕ) :
    Function.Bijective (fun n : Fin (2 ^ k) => parityPrefix k n.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨parityPrefix_fin_injective k, ?_⟩
  simp

/-- The finite Terras equivalence between residues and binary words. -/
noncomputable def parityPrefixFinEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (parityPrefix_fin_bijective k)

@[simp] lemma parityPrefixFinEquiv_apply (k : ℕ) (n : Fin (2 ^ k)) :
    parityPrefixFinEquiv k n = parityPrefix k n.val := rfl

/-- Every binary word has a unique representative modulo `2^k`. -/
lemma exists_unique_parityPrefix (k : ℕ) (w : Fin k → Bool) :
    ∃! n : Fin (2 ^ k), parityPrefix k n.val = w := by
  exact (parityPrefixFinEquiv k).bijective.existsUnique w

/-- Powers of two are nonzero moduli; this local instance also covers `k = 0`. -/
local instance neZeroTwoPow (k : ℕ) : NeZero (2 ^ k) :=
  ⟨pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)⟩

/-- The accelerated parity prefix read on a residue modulo `2^k`. -/
def zmodPrefix (k : ℕ) (x : ZMod (2 ^ k)) : Fin k → Bool :=
  parityPrefix k x.val

@[simp] lemma zmodPrefix_natCast (k n : ℕ) :
    zmodPrefix k (n : ZMod (2 ^ k)) = parityPrefix k n := by
  unfold zmodPrefix
  rw [ZMod.val_natCast, parityPrefix_mod]

lemma zmodPrefix_injective (k : ℕ) : Function.Injective (zmodPrefix k) := by
  intro x y hxy
  apply ZMod.val_injective (2 ^ k)
  let x' : Fin (2 ^ k) := ⟨x.val, ZMod.val_lt x⟩
  let y' : Fin (2 ^ k) := ⟨y.val, ZMod.val_lt y⟩
  have hfin : x' = y' := parityPrefix_fin_injective k hxy
  exact congrArg Fin.val hfin

lemma zmodPrefix_bijective (k : ℕ) : Function.Bijective (zmodPrefix k) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨zmodPrefix_injective k, ?_⟩
  simp [ZMod.card]

/-- Gauss's modular form of the finite Terras encoding. -/
noncomputable def parityPrefixZModEquiv (k : ℕ) :
    ZMod (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (zmodPrefix_bijective k)

@[simp] lemma parityPrefixZModEquiv_apply (k : ℕ) (x : ZMod (2 ^ k)) :
    parityPrefixZModEquiv k x = zmodPrefix k x := rfl

lemma zmodPrefix_eq_iff {k : ℕ} {x y : ZMod (2 ^ k)} :
    zmodPrefix k x = zmodPrefix k y ↔ x = y := by
  constructor
  · intro h
    exact zmodPrefix_injective k h
  · intro h
    rw [h]

/-- The support of a word determines the word. -/
lemma prefix_eq_of_support_eq {k n m : ℕ}
    (h : prefixSupport k n = prefixSupport k m) :
    parityPrefix k n = parityPrefix k m := by
  funext i
  have hi := Finset.ext_iff.mp h i
  simp only [prefixSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact Bool.eq_iff_iff.mpr hi

/-- The odd count is the cardinality of the prefix support. -/
lemma oddCount_eq_card_prefixSupport (n k : ℕ) :
    oddCount n k = (prefixSupport k n).card := by
  unfold oddCount prefixSupport parityPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_boole _ _

/-- Exactly `choose k j` residues below `2^k` have `j` odd prefix entries. -/
theorem card_range_oddCount_eq (k j : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun n => oddCount n k = j)).card =
      Nat.choose k j := by
  classical
  have hcard := Finset.card_nbij
    (s := (Finset.range (2 ^ k)).filter (fun n => oddCount n k = j))
    (t := Finset.univ.powersetCard j)
    (fun n => prefixSupport k n) ?_ ?_ ?_
  · rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [← oddCount_eq_card_prefixSupport]
    exact hn.2
  · intro n hn m hm hnm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn hm
    have hp : parityPrefix k n = parityPrefix k m := prefix_eq_of_support_eq hnm
    exact (parityPrefix_eq_iff_modEq.mp hp).eq_of_lt_of_lt hn.1 hm.1
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    let w : Fin k → Bool := fun i => decide (i ∈ s)
    obtain ⟨n, hn, _⟩ := exists_unique_parityPrefix k w
    have hsupp : prefixSupport k n.val = s := by
      ext i
      simp [prefixSupport, hn, w]
    refine ⟨n.val, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨n.isLt, by rw [oddCount_eq_card_prefixSupport, hsupp, hs]⟩
    · exact hsupp

/-- Adding the modulus leaves the length-`k` parity prefix unchanged. -/
lemma parityPrefix_add_two_pow (k r : ℕ) :
    parityPrefix k (2 ^ k + r) = parityPrefix k r := by
  apply parityPrefix_eq_of_modEq
  simp [Nat.ModEq]

lemma oddCount_add_two_pow (k r : ℕ) :
    oddCount (2 ^ k + r) k = oddCount r k := by
  rw [oddCount_eq_card_prefixSupport, oddCount_eq_card_prefixSupport,
    prefixSupport, prefixSupport, parityPrefix_add_two_pow]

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

/-- The cardinality of the length-`k` dyadic block is `2^k`. -/
@[simp] theorem card_dyadicBlock (k : ℕ) : (dyadicBlock k).card = 2 ^ k := by
  rw [dyadicBlock_eq_image, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b h
    change 2 ^ k + a = 2 ^ k + b at h
    omega

/-- **Exact dyadic-block count.** Exactly `Nat.choose k j` integers in
`Ico (2^k) (2^(k+1))` have `j` odd entries among their first `k` accelerated
parities.  No side condition on `k` or `j` is needed. -/
theorem card_dyadicBlock_oddCount_eq (k j : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k = j)).card =
      Nat.choose k j := by
  classical
  rw [dyadicBlock_eq_image, Finset.filter_image,
    Finset.card_image_of_injective]
  · simpa only [oddCount_add_two_pow] using card_range_oddCount_eq k j
  · intro a b h
    change 2 ^ k + a = 2 ^ k + b at h
    omega

/-- The exact weighted count over all residues in `ZMod (2^k)`. -/
theorem card_zmod_oddCount_eq (k j : ℕ) :
    ((Finset.univ : Finset (ZMod (2 ^ k))).filter
      (fun x => oddCount x.val k = j)).card = Nat.choose k j := by
  classical
  have hcard := Finset.card_nbij
    (s := (Finset.univ : Finset (ZMod (2 ^ k))).filter
      (fun x => oddCount x.val k = j))
    (t := Finset.univ.powersetCard j)
    (fun x => prefixSupport k x.val) ?_ ?_ ?_
  · rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rwa [← oddCount_eq_card_prefixSupport]
  · intro x hx y hy hxy
    apply zmodPrefix_injective k
    exact prefix_eq_of_support_eq hxy
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    let w : Fin k → Bool := fun i => decide (i ∈ s)
    obtain ⟨n, hn, _⟩ := exists_unique_parityPrefix k w
    have hsupp : prefixSupport k n.val = s := by
      ext i
      simp [prefixSupport, hn, w]
    have hval : ((n.val : ZMod (2 ^ k)).val) = n.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt n.isLt]
    refine ⟨(n.val : ZMod (2 ^ k)), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hval, oddCount_eq_card_prefixSupport, hsupp, hs]
    · change prefixSupport k ((n.val : ZMod (2 ^ k)).val) = s
      rw [hval]
      exact hsupp

/-- The number of odd entries never exceeds the prefix length. -/
lemma oddCount_le_length (n k : ℕ) : oddCount n k ≤ k := by
  rw [oddCount_eq_card_prefixSupport]
  calc
    (prefixSupport k n).card ≤ Finset.univ.card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = k := by simp

/-- Exact lower-tail count, with no truncation or side condition on `j`. -/
theorem card_dyadicBlock_oddCount_lt (k j : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k < j)).card =
      ∑ l ∈ Finset.range j, Nat.choose k l := by
  classical
  let s := dyadicBlock k
  let g : ℕ → ℕ := fun n => oddCount n k
  have h := Finset.sum_card_fiberwise_eq_card_filter s (Finset.range j) g
  have hfiber : ∀ l : ℕ,
      (s.filter (fun n => g n = l)).card = Nat.choose k l := by
    intro l
    exact card_dyadicBlock_oddCount_eq k l
  simp_rw [hfiber] at h
  calc
    ((dyadicBlock k).filter (fun n => oddCount n k < j)).card =
        {i ∈ s | g i ∈ Finset.range j}.card := by
      congr 1
      ext n
      simp [s, g]
    _ = _ := h.symm

/-- Exact upper-tail count.  The sum stops at `k`, so it is empty when `j > k`. -/
theorem card_dyadicBlock_le_oddCount (k j : ℕ) :
    ((dyadicBlock k).filter (fun n => j ≤ oddCount n k)).card =
      ∑ l ∈ Finset.Ico j (k + 1), Nat.choose k l := by
  classical
  let s := dyadicBlock k
  let g : ℕ → ℕ := fun n => oddCount n k
  have h := Finset.sum_card_fiberwise_eq_card_filter s (Finset.Ico j (k + 1)) g
  have hfiber : ∀ l : ℕ,
      (s.filter (fun n => g n = l)).card = Nat.choose k l := by
    intro l
    exact card_dyadicBlock_oddCount_eq k l
  simp_rw [hfiber] at h
  calc
    ((dyadicBlock k).filter (fun n => j ≤ oddCount n k)).card =
        {i ∈ s | g i ∈ Finset.Ico j (k + 1)}.card := by
      congr 1
      ext n
      simp only [s, g, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨hn, hlo⟩
        exact ⟨hn, hlo, by have := oddCount_le_length n k; omega⟩
      · rintro ⟨hn, hlo, hhi⟩
        exact ⟨hn, hlo⟩
    _ = _ := h.symm

/-- The strict lower tail below a real multiple of the prefix length. -/
noncomputable def realLowerOddTail (k : ℕ) (c : ℝ) : Finset ℕ := by
  classical
  exact (dyadicBlock k).filter (fun n => (oddCount n k : ℝ) < c * (k : ℝ))

/-- The upper tail above a real multiple of the prefix length. -/
noncomputable def realUpperOddTail (k : ℕ) (c : ℝ) : Finset ℕ := by
  classical
  exact (dyadicBlock k).filter (fun n => c * (k : ℝ) ≤ (oddCount n k : ℝ))

lemma realLowerOddTail_eq_ceil (k : ℕ) (c : ℝ) :
    realLowerOddTail k c =
      (dyadicBlock k).filter (fun n => oddCount n k < Nat.ceil (c * (k : ℝ))) := by
  classical
  ext n
  simp [realLowerOddTail, Nat.lt_ceil]

lemma realUpperOddTail_eq_ceil (k : ℕ) (c : ℝ) :
    realUpperOddTail k c =
      (dyadicBlock k).filter (fun n => Nat.ceil (c * (k : ℝ)) ≤ oddCount n k) := by
  classical
  ext n
  simp [realUpperOddTail, Nat.ceil_le]

/-- Exact strict lower-tail count at a real threshold. -/
theorem card_realLowerOddTail (k : ℕ) (c : ℝ) :
    (realLowerOddTail k c).card =
      ∑ l ∈ Finset.range (Nat.ceil (c * (k : ℝ))), Nat.choose k l := by
  rw [realLowerOddTail_eq_ceil, card_dyadicBlock_oddCount_lt]

/-- Exact upper-tail count at a real threshold, with the ceiling conversion
made explicit.  This is the tail used for the corrected `c_theta < 1/2` case. -/
theorem card_realUpperOddTail (k : ℕ) (c : ℝ) :
    (realUpperOddTail k c).card =
      ∑ l ∈ Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1), Nat.choose k l := by
  rw [realUpperOddTail_eq_ceil, card_dyadicBlock_le_oddCount]

/-- The exact normalized upper-tail mass in the uniform dyadic block. -/
theorem realUpperOddTail_fraction (k : ℕ) (c : ℝ) :
    ((realUpperOddTail k c).card : ℝ) / (2 ^ k : ℕ) =
      ((∑ l ∈ Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1),
        Nat.choose k l : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  rw [card_realUpperOddTail]
  norm_num

/-- The same exact count on the literal interval notation. -/
theorem card_Ico_two_pow_oddCount_eq (k j : ℕ) :
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => oddCount n k = j)).card = Nat.choose k j := by
  exact card_dyadicBlock_oddCount_eq k j

/-- The binomial-count formula is valid in particular for `j = 0` and `j = k`. -/
theorem card_dyadicBlock_oddCount_zero (k : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k = 0)).card = 1 := by
  simp [card_dyadicBlock_oddCount_eq]

theorem card_dyadicBlock_oddCount_self (k : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k = k)).card = 1 := by
  simp [card_dyadicBlock_oddCount_eq]

/-- Counts beyond the prefix length vanish by the same unrestricted formula. -/
theorem card_dyadicBlock_oddCount_eq_zero_of_lt {k j : ℕ} (h : k < j) :
    ((dyadicBlock k).filter (fun n => oddCount n k = j)).card = 0 := by
  rw [card_dyadicBlock_oddCount_eq, Nat.choose_eq_zero_of_lt h]

end CollatzSublinearEntropy

#print axioms CollatzSublinearEntropy.acceleratedStep
#print axioms CollatzSublinearEntropy.oddBit
#print axioms CollatzSublinearEntropy.parityPrefix
#print axioms CollatzSublinearEntropy.oddCount
#print axioms CollatzSublinearEntropy.prefixSupport
#print axioms CollatzSublinearEntropy.dyadicBlock
#print axioms CollatzSublinearEntropy.oddCount_zero
#print axioms CollatzSublinearEntropy.oddCount_succ
#print axioms CollatzSublinearEntropy.oddBit_eq_decide
#print axioms CollatzSublinearEntropy.parityPrefix_zero
#print axioms CollatzSublinearEntropy.parityPrefix_apply_zero
#print axioms CollatzSublinearEntropy.parityPrefix_apply_succ
#print axioms CollatzSublinearEntropy.parityPrefix_succ
#print axioms CollatzSublinearEntropy.acceleratedStep_modEq_of_modEq_two_mul
#print axioms CollatzSublinearEntropy.modEq_two_pow_succ_of_acceleratedStep_modEq
#print axioms CollatzSublinearEntropy.parityPrefix_mod
#print axioms CollatzSublinearEntropy.parityPrefix_eq_of_modEq
#print axioms CollatzSublinearEntropy.parityPrefix_fin_injective
#print axioms CollatzSublinearEntropy.parityPrefix_eq_iff_modEq
#print axioms CollatzSublinearEntropy.parityPrefix_fin_bijective
#print axioms CollatzSublinearEntropy.parityPrefixFinEquiv
#print axioms CollatzSublinearEntropy.parityPrefixFinEquiv_apply
#print axioms CollatzSublinearEntropy.exists_unique_parityPrefix
#print axioms CollatzSublinearEntropy.zmodPrefix
#print axioms CollatzSublinearEntropy.zmodPrefix_natCast
#print axioms CollatzSublinearEntropy.zmodPrefix_injective
#print axioms CollatzSublinearEntropy.zmodPrefix_bijective
#print axioms CollatzSublinearEntropy.parityPrefixZModEquiv
#print axioms CollatzSublinearEntropy.parityPrefixZModEquiv_apply
#print axioms CollatzSublinearEntropy.zmodPrefix_eq_iff
#print axioms CollatzSublinearEntropy.prefix_eq_of_support_eq
#print axioms CollatzSublinearEntropy.oddCount_eq_card_prefixSupport
#print axioms CollatzSublinearEntropy.card_range_oddCount_eq
#print axioms CollatzSublinearEntropy.parityPrefix_add_two_pow
#print axioms CollatzSublinearEntropy.oddCount_add_two_pow
#print axioms CollatzSublinearEntropy.dyadicBlock_eq_image
#print axioms CollatzSublinearEntropy.card_dyadicBlock
#print axioms CollatzSublinearEntropy.card_dyadicBlock_oddCount_eq
#print axioms CollatzSublinearEntropy.card_zmod_oddCount_eq
#print axioms CollatzSublinearEntropy.oddCount_le_length
#print axioms CollatzSublinearEntropy.card_dyadicBlock_oddCount_lt
#print axioms CollatzSublinearEntropy.card_dyadicBlock_le_oddCount
#print axioms CollatzSublinearEntropy.realLowerOddTail
#print axioms CollatzSublinearEntropy.realUpperOddTail
#print axioms CollatzSublinearEntropy.realLowerOddTail_eq_ceil
#print axioms CollatzSublinearEntropy.realUpperOddTail_eq_ceil
#print axioms CollatzSublinearEntropy.card_realLowerOddTail
#print axioms CollatzSublinearEntropy.card_realUpperOddTail
#print axioms CollatzSublinearEntropy.realUpperOddTail_fraction
#print axioms CollatzSublinearEntropy.card_Ico_two_pow_oddCount_eq
#print axioms CollatzSublinearEntropy.card_dyadicBlock_oddCount_zero
#print axioms CollatzSublinearEntropy.card_dyadicBlock_oddCount_self
#print axioms CollatzSublinearEntropy.card_dyadicBlock_oddCount_eq_zero_of_lt
