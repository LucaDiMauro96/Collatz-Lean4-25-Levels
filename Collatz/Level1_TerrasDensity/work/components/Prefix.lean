import Mathlib

/-!
# Finite accelerated-Collatz parity vectors

This file proves the finite Terras encoding: the first `k` parity bits of the
accelerated Collatz orbit determine and are determined by the residue modulo
`2^k`.  No Collatz convergence assertion is used or proved.
-/

namespace CollatzDeltaErgodic

/-- The accelerated Collatz map: divide an even input by two, and send an odd
input `n` to `(3*n+1)/2`. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The parity bit of a natural number. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The infinite accelerated parity vector. -/
def parityVector (n : ℕ) : ℕ → Bool :=
  fun k => oddBit (acceleratedStep^[k] n)

/-- The first `k` bits of the accelerated parity vector. -/
def parityPrefix (k n : ℕ) : Fin k → Bool :=
  fun j => oddBit (acceleratedStep^[j.val] n)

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

/-- The accelerated step descends a congruence modulo `2*M` to a congruence
modulo `M`. -/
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

/-- A converse descent lemma, specialized to powers of two.  Equality of the
input parity bits and of the accelerated steps modulo `2^k` yields equality of
the inputs modulo `2^(k+1)`. -/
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


/-- Reducing modulo `2^k` does not change the first `k` accelerated parity
bits. -/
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

/-- Congruent inputs modulo `2^k` have the same accelerated parity prefix. -/
lemma parityPrefix_eq_of_modEq {k n m : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    parityPrefix k n = parityPrefix k m := by
  rw [← parityPrefix_mod k n, ← parityPrefix_mod k m]
  exact congrArg (parityPrefix k) h

/-- On the canonical representatives `0, ..., 2^k-1`, the accelerated parity
prefix is injective. -/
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
        ⟨acceleratedStep a.val % 2 ^ k,
          Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      let b' : Fin (2 ^ k) :=
        ⟨acceleratedStep b.val % 2 ^ k,
          Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      have ha'b' : a' = b' := ih htailMod
      have hstep : acceleratedStep a.val ≡ acceleratedStep b.val [MOD 2 ^ k] :=
        congrArg Fin.val ha'b'
      have hmod : a.val ≡ b.val [MOD 2 ^ (k + 1)] :=
        modEq_two_pow_succ_of_acceleratedStep_modEq hpar hstep
      exact hmod.eq_of_lt_of_lt a.isLt b.isLt

/-- Two natural numbers have the same length-`k` accelerated parity prefix
if and only if they are congruent modulo `2^k`. -/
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

/-- The finite parity-prefix map is bijective. -/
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

/-- Every binary word of length `k` has a unique representative modulo `2^k`. -/
lemma exists_unique_parityPrefix (k : ℕ) (w : Fin k → Bool) :
    ∃! n : Fin (2 ^ k), parityPrefix k n.val = w := by
  exact (parityPrefixFinEquiv k).bijective.existsUnique w


/-- The accelerated parity prefix read on a residue modulo `2^k`. -/
def zmodPrefix (k : ℕ) (x : ZMod (2 ^ k)) : Fin k → Bool :=
  parityPrefix k x.val

/-- On a canonical natural representative, `zmodPrefix` is the ordinary
parity prefix. -/
lemma zmodPrefix_natCast (k n : ℕ) :
    zmodPrefix k (n : ZMod (2 ^ k)) = parityPrefix k n := by
  unfold zmodPrefix
  rw [ZMod.val_natCast, parityPrefix_mod]

/-- The prefix map on `ZMod (2^k)` is injective. -/
lemma zmodPrefix_injective (k : ℕ) : Function.Injective (zmodPrefix k) := by
  letI : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)⟩
  intro x y hxy
  apply ZMod.val_injective (2 ^ k)
  let x' : Fin (2 ^ k) := ⟨x.val, ZMod.val_lt x⟩
  let y' : Fin (2 ^ k) := ⟨y.val, ZMod.val_lt y⟩
  have hfin : x' = y' := parityPrefix_fin_injective k hxy
  exact congrArg Fin.val hfin

/-- The prefix map on `ZMod (2^k)` is bijective. -/
lemma zmodPrefix_bijective (k : ℕ) : Function.Bijective (zmodPrefix k) := by
  letI : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)⟩
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨zmodPrefix_injective k, ?_⟩
  simp [ZMod.card]

/-- Gauss's finite modular form of the Terras encoding: residues modulo `2^k`
are equivalently binary words of length `k`. -/
noncomputable def parityPrefixZModEquiv (k : ℕ) :
    ZMod (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (zmodPrefix_bijective k)

@[simp] lemma parityPrefixZModEquiv_apply (k : ℕ) (x : ZMod (2 ^ k)) :
    parityPrefixZModEquiv k x = zmodPrefix k x := rfl

lemma zmodPrefix_eq_iff {k : ℕ} {x y : ZMod (2 ^ k)} :
    zmodPrefix k x = zmodPrefix k y ↔ x = y := by
  constructor
  · intro h
    apply zmodPrefix_injective k
    exact h
  · intro h
    rw [h]

/-- Exactly one integer in `0, ..., 2^k-1` realizes a prescribed binary word. -/
lemma card_range_parityPrefix_eq (k : ℕ) (w : Fin k → Bool) :
    ((Finset.range (2 ^ k)).filter (fun n => parityPrefix k n = w)).card = 1 := by
  classical
  obtain ⟨n, hn, hunique⟩ := exists_unique_parityPrefix k w
  rw [Finset.card_eq_one]
  refine ⟨n.val, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · intro hm
    have hmn : (⟨m, hm.1⟩ : Fin (2 ^ k)) = n := hunique _ hm.2
    exact congrArg Fin.val hmn
  · intro h
    subst m
    exact ⟨n.isLt, hn⟩


/-- Under the uniform choice from `0, ..., 2^k-1`, each length-`k` parity
word has exact probability `(1/2)^k`. -/
lemma uniform_parityPrefix_probability (k : ℕ) (w : Fin k → Bool) :
    (((Finset.range (2 ^ k)).filter
      (fun n => parityPrefix k n = w)).card : ℚ) / (2 ^ k : ℕ) =
      (1 / 2 : ℚ) ^ k := by
  rw [card_range_parityPrefix_eq]
  norm_num [div_pow]

end CollatzDeltaErgodic

#print axioms CollatzDeltaErgodic.oddBit_eq_decide
#print axioms CollatzDeltaErgodic.parityPrefix_zero
#print axioms CollatzDeltaErgodic.parityPrefix_apply_zero
#print axioms CollatzDeltaErgodic.parityPrefix_apply_succ
#print axioms CollatzDeltaErgodic.parityPrefix_succ
#print axioms CollatzDeltaErgodic.acceleratedStep_modEq_of_modEq_two_mul
#print axioms CollatzDeltaErgodic.modEq_two_pow_succ_of_acceleratedStep_modEq
#print axioms CollatzDeltaErgodic.parityPrefix_mod
#print axioms CollatzDeltaErgodic.parityPrefix_eq_of_modEq
#print axioms CollatzDeltaErgodic.parityPrefix_fin_injective
#print axioms CollatzDeltaErgodic.parityPrefix_eq_iff_modEq
#print axioms CollatzDeltaErgodic.parityPrefix_fin_bijective
#print axioms CollatzDeltaErgodic.parityPrefixFinEquiv
#print axioms CollatzDeltaErgodic.parityPrefixFinEquiv_apply
#print axioms CollatzDeltaErgodic.exists_unique_parityPrefix
#print axioms CollatzDeltaErgodic.zmodPrefix_natCast
#print axioms CollatzDeltaErgodic.zmodPrefix_injective
#print axioms CollatzDeltaErgodic.zmodPrefix_bijective
#print axioms CollatzDeltaErgodic.parityPrefixZModEquiv
#print axioms CollatzDeltaErgodic.parityPrefixZModEquiv_apply
#print axioms CollatzDeltaErgodic.zmodPrefix_eq_iff
#print axioms CollatzDeltaErgodic.card_range_parityPrefix_eq
#print axioms CollatzDeltaErgodic.uniform_parityPrefix_probability
