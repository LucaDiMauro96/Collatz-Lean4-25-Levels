import Mathlib

/-!
# Level 4: the finite 2-adic Euler--Lagarias residue

This component attaches to every Boolean parity word a compatible family of
residues modulo `2^k`.  The construction is explicit: if `S` is the number of
odd entries and `C` is the Böhm--Sontacchi correction, the residue is
`-C * (3^S)⁻¹`.  Finite Terras uniqueness identifies its parity prefix.

No convergence assertion is used.  In particular, the modulus `2^0 = 1` needs
no special exclusion: all the projection and unit arguments below also hold in
the subsingleton ring `ZMod 1`.
-/

namespace CollatzTwoAdicFinitary

set_option warningAsError true

/-- The Terras--Lagarias accelerated map: an odd step is immediately halved. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The infinite accelerated parity vector. -/
def parityVector (n : ℕ) : ℕ → Bool := fun k => oddBit (acceleratedOrbit n k)

theorem acceleratedStep_of_even {n : ℕ} (h : n % 2 = 0) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, h]

theorem acceleratedStep_of_odd {n : ℕ} (h : n % 2 = 1) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  simp [acceleratedStep, h]

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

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
  let : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)⟩
  intro x y hxy
  apply ZMod.val_injective (2 ^ k)
  let x' : Fin (2 ^ k) := ⟨x.val, ZMod.val_lt x⟩
  let y' : Fin (2 ^ k) := ⟨y.val, ZMod.val_lt y⟩
  have hfin : x' = y' := parityPrefix_fin_injective k hxy
  exact congrArg Fin.val hfin



/-- The prefix map on `ZMod (2^k)` is bijective. -/
lemma zmodPrefix_bijective (k : ℕ) : Function.Bijective (zmodPrefix k) := by
  let : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)⟩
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


/-- Reduction between the finite levels of the 2-adic projective system. -/
def proj2Adic {k l : ℕ} (h : l ≤ k) : ZMod (2 ^ k) →+* ZMod (2 ^ l) :=
  ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ l))

@[simp] theorem proj2Adic_apply {k l : ℕ} (h : l ≤ k) (x : ZMod (2 ^ k)) :
    proj2Adic h x = ZMod.cast x := rfl

@[simp] theorem proj2Adic_natCast {k l : ℕ} (h : l ≤ k) (n : ℕ) :
    proj2Adic h (n : ZMod (2 ^ k)) = (n : ZMod (2 ^ l)) := by
  exact map_natCast (proj2Adic h) n

/-- Projection at the same level is the identity ring homomorphism. -/
theorem proj2Adic_self (k : ℕ) :
    proj2Adic (le_refl k) = RingHom.id (ZMod (2 ^ k)) := by
  ext x
  exact ZMod.cast_id _ x

/-- The finite projections form a projective system. -/
theorem proj2Adic_comp {k l m : ℕ} (hlm : l ≤ m) (hmk : m ≤ k) :
    (proj2Adic hlm).comp (proj2Adic hmk) = proj2Adic (hlm.trans hmk) := by
  exact ZMod.castHom_comp (pow_dvd_pow 2 hlm) (pow_dvd_pow 2 hmk)

/-- Every finite projection is surjective, including projection to `ZMod 1`. -/
theorem proj2Adic_surjective {k l : ℕ} (h : l ≤ k) :
    Function.Surjective (proj2Adic h) := by
  exact ZMod.castHom_surjective (pow_dvd_pow 2 h)

/-- Three is a unit modulo every power of two, by coprimality. -/
theorem isUnit_three (k : ℕ) : IsUnit (3 : ZMod (2 ^ k)) := by
  change IsUnit ((3 : ℕ) : ZMod (2 ^ k))
  apply (ZMod.isUnit_iff_coprime 3 (2 ^ k)).2
  exact (show Nat.Coprime 3 2 by norm_num).pow_right k

/-- Every power of three is a unit modulo every power of two. -/
theorem isUnit_three_pow (k S : ℕ) : IsUnit ((3 : ZMod (2 ^ k)) ^ S) :=
  (isUnit_three k).pow S

/-- Ring projections preserve the inverse of a unit in `ZMod`. -/
theorem proj2Adic_inv_of_isUnit {k l : ℕ} (h : l ≤ k)
    {x : ZMod (2 ^ k)} (hx : IsUnit x) :
    proj2Adic h x⁻¹ = (proj2Adic h x)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← map_mul, ZMod.mul_inv_of_unit x hx, map_one]

/-- Number of odd entries in the first `k` terms of a Boolean word. -/
def wordOdds (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => wordOdds w k + if w k = true then 1 else 0

@[simp] theorem wordOdds_zero (w : ℕ → Bool) : wordOdds w 0 = 0 := rfl

theorem wordOdds_succ_of_false {w : ℕ → Bool} {k : ℕ} (h : w k = false) :
    wordOdds w (k + 1) = wordOdds w k := by
  simp [wordOdds, h]

theorem wordOdds_succ_of_true {w : ℕ → Bool} {k : ℕ} (h : w k = true) :
    wordOdds w (k + 1) = wordOdds w k + 1 := by
  simp [wordOdds, h]

/-- The additive correction determined by a Boolean parity word. -/
def wordCorrection (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if w k = true then 3 * wordCorrection w k + 2 ^ k else wordCorrection w k

@[simp] theorem wordCorrection_zero (w : ℕ → Bool) : wordCorrection w 0 = 0 := rfl

theorem wordCorrection_succ_of_false {w : ℕ → Bool} {k : ℕ} (h : w k = false) :
    wordCorrection w (k + 1) = wordCorrection w k := by
  simp [wordCorrection, h]

theorem wordCorrection_succ_of_true {w : ℕ → Bool} {k : ℕ} (h : w k = true) :
    wordCorrection w (k + 1) = 3 * wordCorrection w k + 2 ^ k := by
  simp [wordCorrection, h]

/-- Odd counts depend only on the displayed finite prefix. -/
theorem wordOdds_eq_of_prefix {w v : ℕ → Bool} {k : ℕ}
    (h : ∀ i, i < k → w i = v i) : wordOdds w k = wordOdds v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have htail : wordOdds w k = wordOdds v k :=
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      simp only [wordOdds, htail, h k (Nat.lt_succ_self k)]

/-- Corrections depend only on the displayed finite prefix. -/
theorem wordCorrection_eq_of_prefix {w v : ℕ → Bool} {k : ℕ}
    (h : ∀ i, i < k → w i = v i) :
    wordCorrection w k = wordCorrection v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have htail : wordCorrection w k = wordCorrection v k :=
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      simp only [wordCorrection, htail, h k (Nat.lt_succ_self k)]

/-- The exact accelerated-Collatz prefix identity, without subtraction. -/
theorem two_pow_mul_orbit_eq_three_pow_mul_add_wordCorrection (n : ℕ) :
    ∀ k : ℕ, 2 ^ k * acceleratedOrbit n k =
      3 ^ wordOdds (parityVector n) k * n + wordCorrection (parityVector n) k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · have hbit : parityVector n k = false := by
          simp [parityVector, oddBit, h]
        have hstep : acceleratedStep (acceleratedOrbit n k) =
            acceleratedOrbit n k / 2 := acceleratedStep_of_even h
        have htwo : 2 * (acceleratedOrbit n k / 2) = acceleratedOrbit n k :=
          Nat.two_mul_div_two_of_even (Nat.even_iff.mpr h)
        rw [acceleratedOrbit_succ, hstep, wordOdds_succ_of_false hbit,
          wordCorrection_succ_of_false hbit]
        calc
          2 ^ (k + 1) * (acceleratedOrbit n k / 2) =
              2 ^ k * (2 * (acceleratedOrbit n k / 2)) := by ring
          _ = 2 ^ k * acceleratedOrbit n k := by rw [htwo]
          _ = 3 ^ wordOdds (parityVector n) k * n +
              wordCorrection (parityVector n) k := ih
      · have hone : acceleratedOrbit n k % 2 = 1 := by omega
        have hbit : parityVector n k = true := by
          simp [parityVector, oddBit, hone]
        have hstep : acceleratedStep (acceleratedOrbit n k) =
            (3 * acceleratedOrbit n k + 1) / 2 := acceleratedStep_of_odd hone
        have htwo : 2 * ((3 * acceleratedOrbit n k + 1) / 2) =
            3 * acceleratedOrbit n k + 1 :=
          Nat.two_mul_div_two_of_even (Nat.even_iff.mpr (by omega))
        rw [acceleratedOrbit_succ, hstep, wordOdds_succ_of_true hbit,
          wordCorrection_succ_of_true hbit]
        calc
          2 ^ (k + 1) * ((3 * acceleratedOrbit n k + 1) / 2) =
              2 ^ k * (2 * ((3 * acceleratedOrbit n k + 1) / 2)) := by ring
          _ = 2 ^ k * (3 * acceleratedOrbit n k + 1) := by rw [htwo]
          _ = 3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ wordOdds (parityVector n) k * n +
              wordCorrection (parityVector n) k) + 2 ^ k := by rw [ih]
          _ = 3 ^ (wordOdds (parityVector n) k + 1) * n +
              (3 * wordCorrection (parityVector n) k + 2 ^ k) := by ring

/-- The additive Böhm--Sontacchi identity on a closed accelerated orbit. -/
theorem cycle_eq_add_word {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    2 ^ k * n = 3 ^ wordOdds (parityVector n) k * n +
      wordCorrection (parityVector n) k := by
  have h := two_pow_mul_orbit_eq_three_pow_mul_add_wordCorrection n k
  rw [hcycle] at h
  exact h

/-- The difference form of the cycle identity is derived in the integers, so
no truncated natural subtraction is involved. -/
theorem cycle_eq_subZ_word {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    ((2 : ℤ) ^ k - 3 ^ wordOdds (parityVector n) k) * (n : ℤ) =
      (wordCorrection (parityVector n) k : ℤ) := by
  have hnat := cycle_eq_add_word hcycle
  have h : (2 : ℤ) ^ k * (n : ℤ) =
      3 ^ wordOdds (parityVector n) k * (n : ℤ) +
        (wordCorrection (parityVector n) k : ℤ) := by
    exact_mod_cast hnat
  linear_combination h

/-- The modulus itself vanishes in `ZMod (2^k)`, also when `k = 0`. -/
theorem two_pow_cast_self (k : ℕ) : (2 : ZMod (2 ^ k)) ^ k = 0 := by
  have h : ((2 ^ k : ℕ) : ZMod (2 ^ k)) = 0 := ZMod.natCast_self (2 ^ k)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Closed modular form of the exact prefix identity. -/
theorem modular_prefix_formula (n k : ℕ) :
    ((2 : ZMod (2 ^ k)) ^ k - 3 ^ wordOdds (parityVector n) k) *
        (n : ZMod (2 ^ k)) =
      (wordCorrection (parityVector n) k : ZMod (2 ^ k)) := by
  have h := congrArg (fun a : ℕ => (a : ZMod (2 ^ k)))
    (two_pow_mul_orbit_eq_three_pow_mul_add_wordCorrection n k)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] at h
  rw [two_pow_cast_self, zero_mul] at h
  rw [two_pow_cast_self, zero_sub]
  linear_combination h

/-- The explicit Euler--Lagarias residue attached to a finite word prefix. -/
noncomputable def eulerLagariasResidue (w : ℕ → Bool) (k : ℕ) : ZMod (2 ^ k) :=
  -(wordCorrection w k : ZMod (2 ^ k)) *
    ((3 : ZMod (2 ^ k)) ^ wordOdds w k)⁻¹

/-- The defining inverse formula satisfies the closed modular equation. -/
theorem eulerLagariasResidue_equation (w : ℕ → Bool) (k : ℕ) :
    ((2 : ZMod (2 ^ k)) ^ k - 3 ^ wordOdds w k) *
        eulerLagariasResidue w k =
      (wordCorrection w k : ZMod (2 ^ k)) := by
  rw [two_pow_cast_self, zero_sub, eulerLagariasResidue]
  calc
    -(3 : ZMod (2 ^ k)) ^ wordOdds w k *
        (-(wordCorrection w k : ZMod (2 ^ k)) *
          ((3 : ZMod (2 ^ k)) ^ wordOdds w k)⁻¹) =
        (wordCorrection w k : ZMod (2 ^ k)) *
          ((3 : ZMod (2 ^ k)) ^ wordOdds w k *
            ((3 : ZMod (2 ^ k)) ^ wordOdds w k)⁻¹) := by ring
    _ = (wordCorrection w k : ZMod (2 ^ k)) := by
      rw [ZMod.mul_inv_of_unit _ (isUnit_three_pow k (wordOdds w k)), mul_one]

/-- On an actual orbit prefix, the explicit residue is the starting integer. -/
theorem eulerLagariasResidue_parityVector (n k : ℕ) :
    eulerLagariasResidue (parityVector n) k = (n : ZMod (2 ^ k)) := by
  apply (isUnit_three_pow k (wordOdds (parityVector n) k)).neg.mul_left_cancel
  have hres := eulerLagariasResidue_equation (parityVector n) k
  have hn := modular_prefix_formula n k
  rw [two_pow_cast_self, zero_sub] at hres hn
  exact hres.trans hn.symm

/-- The closed modular equation has exactly one solution: its explicit residue. -/
theorem eq_eulerLagariasResidue_of_equation {w : ℕ → Bool} {k : ℕ}
    {x : ZMod (2 ^ k)}
    (h : ((2 : ZMod (2 ^ k)) ^ k - 3 ^ wordOdds w k) * x =
      (wordCorrection w k : ZMod (2 ^ k))) :
    x = eulerLagariasResidue w k := by
  apply (isUnit_three_pow k (wordOdds w k)).neg.mul_left_cancel
  rw [two_pow_cast_self, zero_sub] at h
  have hres := eulerLagariasResidue_equation w k
  rw [two_pow_cast_self, zero_sub] at hres
  exact h.trans hres.symm

/-- A natural representative with the prescribed finite parity prefix casts to
exactly the Euler--Lagarias residue of that prefix. -/
theorem eulerLagariasResidue_eq_natCast_of_prefix {w : ℕ → Bool} {k n : ℕ}
    (h : parityPrefix k n = (fun i : Fin k => w i)) :
    eulerLagariasResidue w k = (n : ZMod (2 ^ k)) := by
  have hprefix : ∀ i, i < k → w i = parityVector n i := by
    intro i hi
    have hbit := congrFun h (⟨i, hi⟩ : Fin k)
    exact hbit.symm
  have hS : wordOdds w k = wordOdds (parityVector n) k :=
    wordOdds_eq_of_prefix hprefix
  have hC : wordCorrection w k = wordCorrection (parityVector n) k :=
    wordCorrection_eq_of_prefix hprefix
  unfold eulerLagariasResidue
  rw [hS, hC]
  exact eulerLagariasResidue_parityVector n k

/-- The explicit residue realizes the word from which it was constructed. -/
theorem zmodPrefix_eulerLagariasResidue (w : ℕ → Bool) (k : ℕ) :
    zmodPrefix k (eulerLagariasResidue w k) = (fun i : Fin k => w i) := by
  obtain ⟨n, hn, _⟩ := exists_unique_parityPrefix k (fun i : Fin k => w i)
  rw [eulerLagariasResidue_eq_natCast_of_prefix hn, zmodPrefix_natCast]
  exact hn

/-- Finite parity prefixes characterize the explicit residue among all
residue classes modulo `2^k`. -/
theorem zmodPrefix_eq_iff_eq_eulerLagariasResidue {w : ℕ → Bool} {k : ℕ}
    {x : ZMod (2 ^ k)} :
    zmodPrefix k x = (fun i : Fin k => w i) ↔ x = eulerLagariasResidue w k := by
  constructor
  · intro h
    apply zmodPrefix_injective k
    rw [h, zmodPrefix_eulerLagariasResidue]
  · intro h
    rw [h, zmodPrefix_eulerLagariasResidue]

/-- Existence and uniqueness of a residue with any prescribed parity prefix,
in the explicit Euler--Lagarias form. -/
theorem exists_unique_eulerLagariasResidue (w : ℕ → Bool) (k : ℕ) :
    ∃! x : ZMod (2 ^ k), zmodPrefix k x = (fun i : Fin k => w i) := by
  refine ⟨eulerLagariasResidue w k, zmodPrefix_eulerLagariasResidue w k, ?_⟩
  intro x hx
  exact zmodPrefix_eq_iff_eq_eulerLagariasResidue.mp hx

/-- At level zero all residue classes coincide; no parity calculation is
needed in the degenerate ring `ZMod 1`. -/
theorem eulerLagariasResidue_zero (w : ℕ → Bool) :
    eulerLagariasResidue w 0 = 0 := by
  let : Subsingleton (ZMod (2 ^ 0)) := by
    rw [pow_zero]
    infer_instance
  exact Subsingleton.elim _ _

/-- Projection preserves the initial part of a finite parity prefix. -/
theorem zmodPrefix_proj2Adic {k l : ℕ} (h : l ≤ k) (x : ZMod (2 ^ k)) :
    zmodPrefix l (proj2Adic h x) =
      (fun i : Fin l => zmodPrefix k x (⟨i, Nat.lt_of_lt_of_le i.isLt h⟩ : Fin k)) := by
  let : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)⟩
  rw [← ZMod.natCast_zmod_val x, proj2Adic_natCast,
    zmodPrefix_natCast, zmodPrefix_natCast]
  rfl

/-- The explicit Euler--Lagarias residues form a projective family. -/
theorem proj2Adic_eulerLagariasResidue {k l : ℕ} (h : l ≤ k) (w : ℕ → Bool) :
    proj2Adic h (eulerLagariasResidue w k) = eulerLagariasResidue w l := by
  apply zmodPrefix_eq_iff_eq_eulerLagariasResidue.mp
  rw [zmodPrefix_proj2Adic, zmodPrefix_eulerLagariasResidue]

/-- Compatibility with projection to the degenerate level zero. -/
theorem proj2Adic_eulerLagariasResidue_zero {k : ℕ} (h : 0 ≤ k) (w : ℕ → Bool) :
    proj2Adic h (eulerLagariasResidue w k) = 0 := by
  rw [proj2Adic_eulerLagariasResidue h, eulerLagariasResidue_zero]

/-- Full pairwise coherence for a family of finite dyadic residues. -/
def IsCoherent2AdicFamily (z : (k : ℕ) → ZMod (2 ^ k)) : Prop :=
  ∀ {k l : ℕ} (h : k ≤ l), proj2Adic h (z l) = z k

/-- Every Boolean word determines a fully coherent 2-adic family. -/
theorem isCoherent2AdicFamily_eulerLagariasResidue (w : ℕ → Bool) :
    IsCoherent2AdicFamily (eulerLagariasResidue w) := by
  intro k l h
  exact proj2Adic_eulerLagariasResidue h w

/-- Projections commute with inversion of every power of three. -/
theorem proj2Adic_inv_three_pow {k l : ℕ} (h : l ≤ k) (S : ℕ) :
    proj2Adic h (((3 : ZMod (2 ^ k)) ^ S)⁻¹) =
      ((3 : ZMod (2 ^ l)) ^ S)⁻¹ := by
  rw [proj2Adic_inv_of_isUnit h (isUnit_three_pow k S)]
  simp only [map_pow, map_ofNat]

end CollatzTwoAdicFinitary

#print axioms CollatzTwoAdicFinitary.parityPrefixZModEquiv
#print axioms CollatzTwoAdicFinitary.proj2Adic_comp
#print axioms CollatzTwoAdicFinitary.proj2Adic_surjective
#print axioms CollatzTwoAdicFinitary.isUnit_three_pow
#print axioms CollatzTwoAdicFinitary.two_pow_mul_orbit_eq_three_pow_mul_add_wordCorrection
#print axioms CollatzTwoAdicFinitary.cycle_eq_subZ_word
#print axioms CollatzTwoAdicFinitary.modular_prefix_formula
#print axioms CollatzTwoAdicFinitary.eulerLagariasResidue_equation
#print axioms CollatzTwoAdicFinitary.eq_eulerLagariasResidue_of_equation
#print axioms CollatzTwoAdicFinitary.zmodPrefix_eulerLagariasResidue
#print axioms CollatzTwoAdicFinitary.exists_unique_eulerLagariasResidue
#print axioms CollatzTwoAdicFinitary.proj2Adic_eulerLagariasResidue
#print axioms CollatzTwoAdicFinitary.isCoherent2AdicFamily_eulerLagariasResidue
#print axioms CollatzTwoAdicFinitary.proj2Adic_inv_three_pow
#print axioms CollatzTwoAdicFinitary.eulerLagariasResidue_zero
