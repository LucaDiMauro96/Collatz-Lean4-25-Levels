import Mathlib

/-!
# Level 4: coherent 2-adic integers and the finitary bridge

This autonomous module separates exact projective arithmetic [P], conditional
closure [C], and the new finitary/carry hypotheses [H]. No global Collatz claim
and no custom foundational axiom is made. The source keeps the three earlier
modules independent by copying only the elementary accelerated-map definitions.

The finitary obstruction of the brief is stated with `liminf`. The older
finite-prefix rigidity instead uses `limsup`; these interfaces are not silently
identified. The displayed Level 4 → Level 5 closure takes
`FinitaryCarryObstruction`, `DiophantineFinitePrefixRigidity`, and
`LyapunovDescentHypothesis`, but rigidity plus Lyapunov descent already imply
global convergence by well-founded descent. Under rigidity, Lyapunov descent
is equivalent to the conclusion; the finitary/cycle route is not a weaker
independent convergence hypothesis.

The Euler–Lagarias `parityState` and the finite-word `periodicState` are kept
distinct: no unjustified periodicity assumption identifies them. Likewise,
`binaryBits` reads the `j`-th binary digit with `Nat.testBit`; it is not the
accelerated Collatz parity vector and is not the zeroth bit of each residue.
-/

namespace Collatz2AdicFinitaryBridge


namespace CollatzTwoAdicFinitary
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

namespace CollatzFinitaryBridge

/-- The accelerated Collatz map on natural numbers. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem acceleratedStep_of_even {n : ℕ} (h : n % 2 = 0) :
    acceleratedStep n = n / 2 := by simp [acceleratedStep, h]

theorem acceleratedStep_of_odd {n : ℕ} (h : n % 2 = 1) :
    acceleratedStep n = (3 * n + 1) / 2 := by simp [acceleratedStep, h]
/-!
# Coherent 2-adic integers and finitary natural points

This component uses the inverse system whose level `k` is `ZMod (2 ^ k)`.
Coherence is required for every pair `k ≤ l`, rather than only for adjacent
levels.  The level-zero ring is the subsingleton ring `ZMod 1`; none of the
injectivity arguments uses that level.
-/


set_option warningAsError true

/-- A point of the inverse limit of the rings `ZMod (2 ^ k)`, presented as a
coherent sequence.  The divisibility proof is determined by `k ≤ l`. -/
structure Coherent2AdicInt where
  residue : (k : ℕ) → ZMod (2 ^ k)
  coherent : ∀ {k l : ℕ}, (h : k ≤ l) →
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ k)) (residue l) = residue k

namespace Coherent2AdicInt

/-- Extensionality for coherent 2-adic integers. -/
@[ext] theorem ext {z w : Coherent2AdicInt}
    (h : ∀ k, z.residue k = w.residue k) : z = w := by
  cases z with
  | mk zr zc =>
      cases w with
      | mk wr wc =>
          have hr : zr = wr := funext h
          subst hr
          rfl

/-- The zeroth residue carries no information. -/
theorem residue_zero_eq_zero (z : Coherent2AdicInt) : z.residue 0 = 0 := by
  have : Subsingleton (ZMod (2 ^ 0)) := by
    rw [pow_zero]
    infer_instance
  exact Subsingleton.elim _ _

/-- Projecting a representative to a lower level is casting its least
nonnegative representative. -/
theorem castHom_val (z : Coherent2AdicInt) {k l : ℕ} (h : k ≤ l) :
    ((z.residue l).val : ZMod (2 ^ k)) = z.residue k := by
  have hc := z.coherent h
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hc
  exact hc

/-- Coherence expressed as a congruence of least nonnegative representatives. -/
theorem val_modEq (z : Coherent2AdicInt) {k l : ℕ} (h : k ≤ l) :
    (z.residue l).val ≡ (z.residue k).val [MOD 2 ^ k] := by
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  exact z.castHom_val h

end Coherent2AdicInt

/-- The canonical diagonal image of a natural number. -/
def natTo2Adic (n : ℕ) : Coherent2AdicInt where
  residue _ := n
  coherent h := by
    exact map_natCast (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ _))) n

@[simp] theorem natTo2Adic_residue (n k : ℕ) :
    (natTo2Adic n).residue k = (n : ZMod (2 ^ k)) := rfl

/-- The diagonal embedding of natural numbers is injective.  The modulus is
chosen strictly larger than both candidate numbers; in particular `k ≠ 0`. -/
theorem natTo2Adic_injective : Function.Injective natTo2Adic := by
  intro m n h
  let k := m + n + 1
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hm : m < 2 ^ k := by dsimp [k] at hk ⊢; omega
  have hn : n < 2 ^ k := by dsimp [k] at hk ⊢; omega
  have hv := congrArg (fun z : Coherent2AdicInt => (z.residue k).val) h
  change (m : ZMod (2 ^ k)).val = (n : ZMod (2 ^ k)).val at hv
  rwa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hn] at hv

@[simp] theorem natTo2Adic_inj {m n : ℕ} : natTo2Adic m = natTo2Adic n ↔ m = n :=
  natTo2Adic_injective.eq_iff

/-- Natural points are exactly the points whose residues are eventually the
cast of one fixed natural number. -/
def IsFinitary (z : Coherent2AdicInt) : Prop := ∃ n : ℕ, z = natTo2Adic n

/-- Eventual equality to a natural residue, with an explicit threshold. -/
def HasNaturalResidueTail (z : Coherent2AdicInt) : Prop :=
  ∃ n L : ℕ, ∀ k : ℕ, L ≤ k → z.residue k = (n : ZMod (2 ^ k))

/-- A natural point can be recovered from any natural-residue tail.  Given an
arbitrary level `k`, coherence projects a witness at `max k L` down to `k`.
Thus comparison at one fixed level is not being mistaken for this theorem. -/
theorem isFinitary_iff_hasNaturalResidueTail (z : Coherent2AdicInt) :
    IsFinitary z ↔ HasNaturalResidueTail z := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, 0, fun k _ => rfl⟩
  · rintro ⟨n, L, htail⟩
    refine ⟨n, Coherent2AdicInt.ext fun k => ?_⟩
    let l := max k L
    have hkl : k ≤ l := le_max_left _ _
    have hLl : L ≤ l := le_max_right _ _
    have hc := z.coherent hkl
    rw [htail l hLl] at hc
    have hn : ((n : ZMod (2 ^ l)).cast : ZMod (2 ^ k)) = n :=
      ZMod.cast_natCast (pow_dvd_pow 2 hkl) n
    rw [ZMod.castHom_apply, hn] at hc
    exact hc.symm

/-- A convenient form of the tail characterization. -/
theorem eq_natTo2Adic_of_residue_tail {z : Coherent2AdicInt} {n L : ℕ}
    (h : ∀ k : ℕ, L ≤ k → z.residue k = (n : ZMod (2 ^ k))) :
    z = natTo2Adic n := by
  apply Coherent2AdicInt.ext
  intro k
  let l := max k L
  have hkl : k ≤ l := le_max_left _ _
  have hLl : L ≤ l := le_max_right _ _
  have hc := z.coherent hkl
  rw [h l hLl] at hc
  have hn : ((n : ZMod (2 ^ l)).cast : ZMod (2 ^ k)) = n :=
    ZMod.cast_natCast (pow_dvd_pow 2 hkl) n
  rw [ZMod.castHom_apply, hn] at hc
  exact hc.symm


/-- Halving respects the projected congruence when both representatives are
even.  The modulus drops from `2 ^ (k + 1)` to `2 ^ k`. -/
theorem natCast_div_two_eq_of_modEq {a b k : ℕ}
    (h : a ≡ b [MOD 2 ^ (k + 1)]) (ha : 2 ∣ a) (hb : 2 ∣ b) :
    ((a / 2 : ℕ) : ZMod (2 ^ k)) = ((b / 2 : ℕ) : ZMod (2 ^ k)) := by
  rw [ZMod.natCast_eq_natCast_iff]
  apply Nat.ModEq.mul_left_cancel' (c := 2) (by norm_num)
  rw [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]
  simpa [pow_succ, Nat.mul_comm] using h

/-- The residue at level `k` of the accelerated 2-adic step.  One extra binary
digit makes both divisions by two well-defined modulo `2 ^ k`. -/
def twoAdicStepResidue (z : Coherent2AdicInt) (k : ℕ) : ZMod (2 ^ k) :=
  if z.residue 1 = 0 then
    ((z.residue (k + 1)).val / 2 : ℕ)
  else
    (((3 * (z.residue (k + 1)).val + 1) / 2 : ℕ) : ZMod (2 ^ k))

namespace Coherent2AdicInt

/-- In the even branch, every positive-level representative is even. -/
theorem two_dvd_val_of_residue_one_eq_zero (z : Coherent2AdicInt)
    (hp : z.residue 1 = 0) (k : ℕ) : 2 ∣ (z.residue (k + 1)).val := by
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  have hc : ((z.residue (k + 1)).val : ZMod 2) = z.residue 1 := by
    simpa using z.castHom_val (show 1 ≤ k + 1 by omega)
  exact hc.trans hp

/-- In the odd branch, `3z+1` is even at every positive level. -/
theorem two_dvd_three_mul_val_add_one_of_residue_one_ne_zero
    (z : Coherent2AdicInt) (hp : z.residue 1 ≠ 0) (k : ℕ) :
    2 ∣ 3 * (z.residue (k + 1)).val + 1 := by
  have hc : ((z.residue (k + 1)).val : ZMod 2) = z.residue 1 := by
    simpa using z.castHom_val (show 1 ≤ k + 1 by omega)
  have hn : ¬ 2 ∣ (z.residue (k + 1)).val := by
    intro hd
    have hz : ((z.residue (k + 1)).val : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 2).mpr hd
    apply hp
    rw [← hc, hz]
  have hm : (z.residue (k + 1)).val % 2 = 1 := by omega
  omega

end Coherent2AdicInt

/-- The accelerated Collatz step on the coherent inverse limit.  Its defining
parity is the residue modulo two, and its coherence proof uses all pairwise
projections. -/
def twoAdicStep (z : Coherent2AdicInt) : Coherent2AdicInt where
  residue := twoAdicStepResidue z
  coherent := by
    intro k l hkl
    have hxy := z.val_modEq (Nat.add_le_add_right hkl 1)
    by_cases hp : z.residue 1 = 0
    · simp only [twoAdicStepResidue, hp, ↓reduceIte, map_natCast]
      exact natCast_div_two_eq_of_modEq hxy
        (z.two_dvd_val_of_residue_one_eq_zero hp l)
        (z.two_dvd_val_of_residue_one_eq_zero hp k)
    · simp only [twoAdicStepResidue, hp, ↓reduceIte, map_natCast]
      apply natCast_div_two_eq_of_modEq ((hxy.mul_left 3).add_right 1)
      · exact z.two_dvd_three_mul_val_add_one_of_residue_one_ne_zero hp l
      · exact z.two_dvd_three_mul_val_add_one_of_residue_one_ne_zero hp k

@[simp] theorem twoAdicStep_residue (z : Coherent2AdicInt) (k : ℕ) :
    (twoAdicStep z).residue k = twoAdicStepResidue z k := rfl


/-- On diagonal natural points, the coherent step is exactly the Terras
accelerated step from Level 1. -/
theorem twoAdicStep_natTo2Adic (n : ℕ) :
    twoAdicStep (natTo2Adic n) = natTo2Adic (acceleratedStep n) := by
  apply Coherent2AdicInt.ext
  intro k
  change twoAdicStepResidue (natTo2Adic n) k =
    (acceleratedStep n : ZMod (2 ^ k))
  have hpar : (n % 2 ^ (k + 1)) % 2 = n % 2 :=
    (Nat.mod_modEq n (2 ^ (k + 1))).of_dvd
      (dvd_pow_self 2 (Nat.succ_ne_zero k))
  by_cases hn : n % 2 = 0
  · have hp : (natTo2Adic n).residue 1 = 0 := by
      change (n : ZMod 2) = 0
      exact (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_iff_mod_eq_zero.mpr hn)
    unfold twoAdicStepResidue
    rw [if_pos hp]
    simp only [natTo2Adic_residue, ZMod.val_natCast, acceleratedStep_of_even hn]
    exact natCast_div_two_eq_of_modEq (Nat.mod_modEq n (2 ^ (k + 1)))
      (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (Nat.dvd_iff_mod_eq_zero.mpr hn)
  · have hn1 : n % 2 = 1 := by omega
    have hp : (natTo2Adic n).residue 1 ≠ 0 := by
      change (n : ZMod 2) ≠ 0
      intro hzero
      have hd := (ZMod.natCast_eq_zero_iff n 2).mp hzero
      have hm := Nat.dvd_iff_mod_eq_zero.mp hd
      omega
    unfold twoAdicStepResidue
    rw [if_neg hp]
    simp only [natTo2Adic_residue, ZMod.val_natCast, acceleratedStep_of_odd hn1]
    exact natCast_div_two_eq_of_modEq
      (((Nat.mod_modEq n (2 ^ (k + 1))).mul_left 3).add_right 1)
      (by omega) (by omega)

/-- Iteration of the coherent accelerated step. -/
def twoAdicOrbit (z : Coherent2AdicInt) (k : ℕ) : Coherent2AdicInt :=
  twoAdicStep^[k] z

@[simp] theorem twoAdicOrbit_zero (z : Coherent2AdicInt) : twoAdicOrbit z 0 = z := rfl

theorem twoAdicOrbit_succ (z : Coherent2AdicInt) (k : ℕ) :
    twoAdicOrbit z (k + 1) = twoAdicStep (twoAdicOrbit z k) := by
  exact Function.iterate_succ_apply' twoAdicStep k z

/-- Coherent orbit dynamics restrict to the Level 1 accelerated orbit. -/
theorem twoAdicOrbit_natTo2Adic (n k : ℕ) :
    twoAdicOrbit (natTo2Adic n) k = natTo2Adic (acceleratedOrbit n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [twoAdicOrbit_succ, ih, twoAdicStep_natTo2Adic, acceleratedOrbit_succ]

/-- The coherent step preserves natural-image (finitary) points. -/
theorem IsFinitary.twoAdicStep {z : Coherent2AdicInt} (hz : IsFinitary z) :
    IsFinitary (twoAdicStep z) := by
  rcases hz with ⟨n, rfl⟩
  exact ⟨acceleratedStep n, by rw [twoAdicStep_natTo2Adic]⟩

/-- Every finite coherent iterate of a finitary point is finitary. -/
theorem IsFinitary.twoAdicOrbit {z : Coherent2AdicInt} (hz : IsFinitary z) (k : ℕ) :
    IsFinitary (twoAdicOrbit z k) := by
  rcases hz with ⟨n, rfl⟩
  exact ⟨acceleratedOrbit n k, by rw [twoAdicOrbit_natTo2Adic]⟩


/-- The least nonnegative representatives are uniformly bounded. -/
def HasBoundedResidues (z : Coherent2AdicInt) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, (z.residue k).val ≤ B

/-- Bounded least nonnegative representatives characterize the natural image.
For the reverse direction, choose a level `L` with `B < 2 ^ L`.  Coherence
forces every later representative to project to the one at `L`; since it is
already below `2 ^ L`, the two representatives coincide. -/
theorem isFinitary_iff_hasBoundedResidues (z : Coherent2AdicInt) :
    IsFinitary z ↔ HasBoundedResidues z := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n, fun k => ?_⟩
    rw [natTo2Adic_residue, ZMod.val_natCast]
    exact Nat.mod_le _ _
  · rintro ⟨B, hB⟩
    let L := B + 1
    have hL : L < 2 ^ L := Nat.lt_two_pow_self
    have hBL : B < 2 ^ L := by dsimp [L] at hL ⊢; omega
    apply (isFinitary_iff_hasNaturalResidueTail z).mpr
    refine ⟨(z.residue L).val, L, fun k hLk => ?_⟩
    have hc := congrArg ZMod.val (z.castHom_val hLk)
    have hk : (z.residue k).val < 2 ^ L := (hB k).trans_lt hBL
    rw [ZMod.val_natCast_of_lt hk] at hc
    rw [← ZMod.natCast_zmod_val (z.residue k), hc]

/-- The diagonal 2-adic integer `-1`. -/
def negOneTo2Adic : Coherent2AdicInt where
  residue _ := -1
  coherent _ := by simp only [map_neg, map_one]

/-- At the positive level `k = 1`, `-1` agrees with the natural number `1`. -/
theorem negOneTo2Adic_residue_one :
    negOneTo2Adic.residue 1 = (natTo2Adic 1).residue 1 := by
  change (-1 : ZMod 2) = (1 : ZMod 2)
  decide

/-- The coherent point `-1` is not in the natural image: at a modulus larger
than `n + 1`, its least representative is `2 ^ k - 1`, not `n`. -/
theorem negOneTo2Adic_not_isFinitary : ¬ IsFinitary negOneTo2Adic := by
  rintro ⟨n, h⟩
  let k := n + 2
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hn : n < 2 ^ k := by dsimp [k] at hk ⊢; omega
  have hmod : 2 ^ k = (2 ^ k - 1) + 1 := by
    have hp := Nat.two_pow_pos k
    omega
  have hv := congrArg (fun z : Coherent2AdicInt => (z.residue k).val) h
  change (-1 : ZMod (2 ^ k)).val = (n : ZMod (2 ^ k)).val at hv
  rw [ZMod.val_natCast_of_lt hn, hmod, ZMod.val_neg_one] at hv
  dsimp [k] at hv hk
  omega

/-- Agreement with a natural residue at one positive level does not imply
finitariness.  This is the sharp obstruction to dropping the tail (or bounded
representative) hypothesis from the characterization above. -/
theorem not_isFinitary_of_residue_one_agreement :
    ¬ (∀ z : Coherent2AdicInt, ∀ n : ℕ,
      z.residue 1 = (natTo2Adic n).residue 1 → IsFinitary z) := by
  intro h
  exact negOneTo2Adic_not_isFinitary
    (h negOneTo2Adic 1 negOneTo2Adic_residue_one)
end CollatzFinitaryBridge

namespace CollatzFinitaryBridge
/-!
# Periodic affine words and their coherent 2-adic residues

This file is an autonomous Level 4 component.  It proves the exact affine
cycle identity for a prescribed parity word, constructs its coherent residues
modulo every `2^L`, and characterizes the ordinary integers represented by
those residues.  The affine word map is deliberately not asserted to be the
Collatz map unless a separate parity-realization theorem is supplied.

No subtraction on natural numbers is used in the cycle equation.  The modulus
`2^0 = 1` is included in all coherence statements.
-/

set_option warningAsError true


open scoped BigOperators

/-- The coefficient occurring in a period-`k` word with `S` odd steps. -/
def periodicLambda (k S : ℕ) : ℤ := 2 ^ k - 3 ^ S

/-- The affine map prescribed by one bit; `true` selects the odd branch. -/
def affineStep (b : Bool) (z : ℚ) : ℚ :=
  if b then (3 * z + 1) / 2 else z / 2

/-- Run the affine branches prescribed by a finite word, from left to right. -/
def affineRun : (k : ℕ) → (Fin k → Bool) → ℚ → ℚ
  | 0, _, z => z
  | k + 1, w, z => affineStep (w (Fin.last k)) (affineRun k (Fin.init w) z)

/-- The number of odd entries of a finite word. -/
def wordOdds : (k : ℕ) → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, w => wordOdds k (Fin.init w) + if w (Fin.last k) then 1 else 0

/-- The additive correction of a finite word, with the same recurrence as in
Level 3: an odd bit at time `k` contributes `2^k` after multiplication by 3. -/
def wordCorrection : (k : ℕ) → (Fin k → Bool) → ℤ
  | 0, _ => 0
  | k + 1, w =>
      if w (Fin.last k) then 3 * wordCorrection k (Fin.init w) + 2 ^ k
      else wordCorrection k (Fin.init w)

@[simp] theorem affineRun_zero (w : Fin 0 → Bool) (z : ℚ) : affineRun 0 w z = z := rfl
@[simp] theorem wordOdds_zero (w : Fin 0 → Bool) : wordOdds 0 w = 0 := rfl
@[simp] theorem wordCorrection_zero (w : Fin 0 → Bool) : wordCorrection 0 w = 0 := rfl

/-- Exact affine evolution over a finite word. -/
theorem two_pow_mul_affineRun (k : ℕ) (w : Fin k → Bool) (z : ℚ) :
    (2 : ℚ) ^ k * affineRun k w z =
      3 ^ wordOdds k w * z + wordCorrection k w := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : w (Fin.last k) = true
      · have hprev := ih (Fin.init w)
        simp only [affineRun, wordOdds, wordCorrection, h, ↓reduceIte,
          Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        calc
          (2 : ℚ) ^ (k + 1) *
                ((3 * affineRun k (Fin.init w) z + 1) / 2) =
              3 * (2 ^ k * affineRun k (Fin.init w) z) + 2 ^ k := by ring
          _ = 3 * (3 ^ wordOdds k (Fin.init w) * z +
                wordCorrection k (Fin.init w)) + 2 ^ k := by rw [hprev]
          _ = 3 ^ (wordOdds k (Fin.init w) + 1) * z +
                (3 * wordCorrection k (Fin.init w) + 2 ^ k) := by ring
      · have hb : w (Fin.last k) = false := Bool.eq_false_of_not_eq_true h
        have hprev := ih (Fin.init w)
        simp only [affineRun, wordOdds, wordCorrection, hb, Bool.false_eq_true,
          ↓reduceIte, add_zero]
        calc
          (2 : ℚ) ^ (k + 1) * (affineRun k (Fin.init w) z / 2) =
              2 ^ k * affineRun k (Fin.init w) z := by ring
          _ = 3 ^ wordOdds k (Fin.init w) * z + wordCorrection k (Fin.init w) := hprev

/-- The exact cycle equation, in integers, for an integer fixed point of the
prescribed affine word map. -/
theorem cycle_equation_of_affine_fixed {k : ℕ} {w : Fin k → Bool} {z : ℤ}
    (hz : affineRun k w (z : ℚ) = (z : ℚ)) :
    periodicLambda k (wordOdds k w) * z = wordCorrection k w := by
  have h := two_pow_mul_affineRun k w (z : ℚ)
  rw [hz] at h
  have hQ : (periodicLambda k (wordOdds k w) : ℚ) * (z : ℚ) =
      (wordCorrection k w : ℚ) := by
    unfold periodicLambda
    push_cast
    linear_combination h
  exact_mod_cast hQ

/-- Conversely, the cycle equation forces a fixed point.  This also covers
`k = 0`, where `periodicLambda 0 0 = 0` and the correction vanishes. -/
theorem affine_fixed_of_cycle_equation {k : ℕ} {w : Fin k → Bool} {z : ℤ}
    (hz : periodicLambda k (wordOdds k w) * z = wordCorrection k w) :
    affineRun k w (z : ℚ) = (z : ℚ) := by
  have h := two_pow_mul_affineRun k w (z : ℚ)
  have hzQ : (periodicLambda k (wordOdds k w) : ℚ) * (z : ℚ) =
      (wordCorrection k w : ℚ) := by exact_mod_cast hz
  have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h2
  rw [h]
  unfold periodicLambda at hzQ
  push_cast at hzQ
  linear_combination -hzQ

/-- Existence of an ordinary integer affine fixed point is exactly
divisibility of the correction by the cycle coefficient. -/
theorem exists_int_affine_fixed_iff_lambda_dvd_correction (k : ℕ) (w : Fin k → Bool) :
    (∃ z : ℤ, affineRun k w (z : ℚ) = (z : ℚ)) ↔
      periodicLambda k (wordOdds k w) ∣ wordCorrection k w := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, (cycle_equation_of_affine_fixed hz).symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, affine_fixed_of_cycle_equation hz.symm⟩

/-- For a positive period, the cycle coefficient is odd. -/
theorem odd_periodicLambda {k : ℕ} (hk : 0 < k) (S : ℕ) : Odd (periodicLambda k S) := by
  have h2 : Even ((2 : ℤ) ^ k) := Int.even_pow.mpr ⟨even_two, Nat.ne_of_gt hk⟩
  have h3 : Odd ((3 : ℤ) ^ S) := Int.odd_pow.mpr (Or.inl ⟨1, by norm_num⟩)
  exact h2.sub_odd h3

/-- In particular, a positive-period cycle coefficient is nonzero. -/
theorem periodicLambda_ne_zero {k : ℕ} (hk : 0 < k) (S : ℕ) :
    periodicLambda k S ≠ 0 := by
  have h := odd_periodicLambda hk S
  intro hz
  rw [hz] at h
  simp at h

/-- The cycle coefficient is a unit modulo every `2^L`, including `L = 0`. -/
theorem isUnit_periodicLambda_zmod {k : ℕ} (hk : 0 < k) (S L : ℕ) :
    IsUnit (periodicLambda k S : ZMod (2 ^ L)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  have hc : IsCoprime (2 : ℤ) (periodicLambda k S) :=
    Int.isCoprime_two_left.mpr (odd_periodicLambda hk S)
  simpa using hc.pow_left (m := L)

/-- The canonical residue of a periodic word modulo `2^L`. -/
noncomputable def periodicResidue {k : ℕ} (_hk : 0 < k) (S : ℕ) (C : ℤ) (L : ℕ) :
    ZMod (2 ^ L) :=
  (periodicLambda k S : ZMod (2 ^ L))⁻¹ * (C : ZMod (2 ^ L))

/-- The global cycle equation holds at every finite 2-adic stage. -/
theorem lambda_mul_periodicResidue {k : ℕ} (hk : 0 < k) (S : ℕ) (C : ℤ) (L : ℕ) :
    (periodicLambda k S : ZMod (2 ^ L)) * periodicResidue hk S C L =
      (C : ZMod (2 ^ L)) := by
  unfold periodicResidue
  rw [← mul_assoc, ZMod.mul_inv_of_unit _ (isUnit_periodicLambda_zmod hk S L), one_mul]

/-- The usual downward projection between dyadic residue rings. -/
def residueProj {l m : ℕ} (h : l ≤ m) : ZMod (2 ^ m) →+* ZMod (2 ^ l) :=
  ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ l))

/-- A family of residues is coherent when every downward projection is exact. -/
def IsDyadicCoherent (z : (L : ℕ) → ZMod (2 ^ L)) : Prop :=
  ∀ {l m : ℕ} (h : l ≤ m), residueProj h (z m) = z l

/-- At stage zero the target is `ZMod 1`; coherence and unitness need no
nonzero-modulus instance. -/
theorem periodicResidue_at_zero {k : ℕ} (hk : 0 < k) (S : ℕ) (C : ℤ) :
    periodicResidue hk S C 0 = 0 := by
  change (show ZMod 1 from periodicResidue hk S C 0) = (0 : ZMod 1)
  exact Subsingleton.elim _ _

/-- Coherence of the canonical periodic residues.  The proof cancels a unit,
so it does not rely on a bogus preservation theorem for arbitrary `ZMod.inv`. -/
theorem isDyadicCoherent_periodicResidue {k : ℕ} (hk : 0 < k) (S : ℕ) (C : ℤ) :
    IsDyadicCoherent (periodicResidue hk S C) := by
  intro l m hlm
  apply (isUnit_periodicLambda_zmod hk S l).mul_left_cancel
  calc
    (periodicLambda k S : ZMod (2 ^ l)) * residueProj hlm (periodicResidue hk S C m) =
        residueProj hlm ((periodicLambda k S : ZMod (2 ^ m)) *
          periodicResidue hk S C m) := by simp
    _ = residueProj hlm (C : ZMod (2 ^ m)) := by rw [lambda_mul_periodicResidue]
    _ = (C : ZMod (2 ^ l)) := by simp
    _ = (periodicLambda k S : ZMod (2 ^ l)) * periodicResidue hk S C l :=
      (lambda_mul_periodicResidue hk S C l).symm

/-- If an ordinary integer has all the periodic residues, its difference from
the rational candidate is divisible by every power of two. -/
theorem exists_int_cast_periodicResidue_iff_lambda_dvd {k : ℕ} (hk : 0 < k)
    (S : ℕ) (C : ℤ) :
    (∃ z : ℤ, ∀ L : ℕ, (z : ZMod (2 ^ L)) = periodicResidue hk S C L) ↔
      periodicLambda k S ∣ C := by
  constructor
  · rintro ⟨z, hz⟩
    have hdvd : ∀ L : ℕ, 2 ^ L ∣ (C - periodicLambda k S * z).natAbs := by
      intro L
      have hcast : ((periodicLambda k S * z : ℤ) : ZMod (2 ^ L)) =
          (C : ZMod (2 ^ L)) := by
        rw [Int.cast_mul, hz, lambda_mul_periodicResidue]
      have hdivZ : ((2 ^ L : ℕ) : ℤ) ∣ C - periodicLambda k S * z :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub
          (periodicLambda k S * z) C (2 ^ L)).mp hcast
      exact Int.natCast_dvd.mp hdivZ
    have hzero : C - periodicLambda k S * z = 0 := by
      by_contra hn
      have hpos : 0 < (C - periodicLambda k S * z).natAbs := Int.natAbs_pos.mpr hn
      have hle := Nat.le_of_dvd hpos (hdvd (C - periodicLambda k S * z).natAbs)
      exact (Nat.not_le_of_lt Nat.lt_two_pow_self) hle
    exact ⟨z, sub_eq_zero.mp hzero⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, fun L => ?_⟩
    apply (isUnit_periodicLambda_zmod hk S L).mul_left_cancel
    calc
      (periodicLambda k S : ZMod (2 ^ L)) * (z : ZMod (2 ^ L)) =
          (C : ZMod (2 ^ L)) := by rw [← Int.cast_mul, ← hz]
      _ = (periodicLambda k S : ZMod (2 ^ L)) * periodicResidue hk S C L :=
        (lambda_mul_periodicResidue hk S C L).symm

/-- The correction of every prescribed word is nonnegative. -/
theorem wordCorrection_nonneg (k : ℕ) (w : Fin k → Bool) : 0 ≤ wordCorrection k w := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hprev := ih (Fin.init w)
      by_cases h : w (Fin.last k) = true
      · simp only [wordCorrection, h, ↓reduceIte]
        have hp : (0 : ℤ) < 2 ^ k := pow_pos (by norm_num) _
        omega
      · have hb : w (Fin.last k) = false := Bool.eq_false_of_not_eq_true h
        simpa only [wordCorrection, hb, Bool.false_eq_true, ↓reduceIte] using hprev

/-- A word containing an odd entry has strictly positive correction. -/
theorem wordCorrection_pos_of_wordOdds_pos {k : ℕ} {w : Fin k → Bool}
    (hS : 0 < wordOdds k w) : 0 < wordCorrection k w := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases h : w (Fin.last k) = true
      · simp only [wordCorrection, h, ↓reduceIte]
        have hn := wordCorrection_nonneg k (Fin.init w)
        have hp : (0 : ℤ) < 2 ^ k := pow_pos (by norm_num) _
        omega
      · have hb : w (Fin.last k) = false := Bool.eq_false_of_not_eq_true h
        simp only [wordOdds, hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hS
        simp only [wordCorrection, hb, Bool.false_eq_true, ↓reduceIte]
        exact ih hS

/-- The unique rational fixed point for a positive period. -/
theorem affine_fixed_unique {k : ℕ} (hk : 0 < k) {w : Fin k → Bool} {z : ℚ}
    (hz : affineRun k w z = z) :
    z = (wordCorrection k w : ℚ) / (periodicLambda k (wordOdds k w) : ℚ) := by
  have h := two_pow_mul_affineRun k w z
  rw [hz] at h
  have hΛ : (periodicLambda k (wordOdds k w) : ℚ) ≠ 0 := by
    exact_mod_cast periodicLambda_ne_zero hk (wordOdds k w)
  apply (eq_div_iff hΛ).mpr
  unfold periodicLambda
  push_cast
  linear_combination h

/-- The canonical rational fixed point really is fixed. -/
theorem affineRun_canonicalRational {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) :
    affineRun k w ((wordCorrection k w : ℚ) /
      (periodicLambda k (wordOdds k w) : ℚ)) =
        (wordCorrection k w : ℚ) / (periodicLambda k (wordOdds k w) : ℚ) := by
  have hΛZ : periodicLambda k (wordOdds k w) ≠ 0 := periodicLambda_ne_zero hk _
  have hΛ : (periodicLambda k (wordOdds k w) : ℚ) ≠ 0 := by exact_mod_cast hΛZ
  have hcycle : (periodicLambda k (wordOdds k w) : ℚ) *
      ((wordCorrection k w : ℚ) / (periodicLambda k (wordOdds k w) : ℚ)) =
        (wordCorrection k w : ℚ) := by field_simp
  have h := two_pow_mul_affineRun k w ((wordCorrection k w : ℚ) /
    (periodicLambda k (wordOdds k w) : ℚ))
  have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h2
  rw [h]
  unfold periodicLambda at hcycle ⊢
  push_cast at hcycle ⊢
  linear_combination -hcycle

/-- Under explicit positivity of the coefficient, a word with an odd entry
has a positive canonical rational fixed point. -/
theorem canonicalRational_pos {k : ℕ} {w : Fin k → Bool}
    (hΛ : 0 < periodicLambda k (wordOdds k w)) (hS : 0 < wordOdds k w) :
    0 < (wordCorrection k w : ℚ) / (periodicLambda k (wordOdds k w) : ℚ) := by
  apply div_pos
  · exact_mod_cast wordCorrection_pos_of_wordOdds_pos hS
  · exact_mod_cast hΛ

/-- If divisibility holds as well, the unique integer fixed point is positive.
The coefficient-positivity hypothesis is indispensable; see the example below. -/
theorem int_affine_fixed_pos {k : ℕ} (hk : 0 < k) {w : Fin k → Bool} {z : ℤ}
    (hz : affineRun k w (z : ℚ) = (z : ℚ))
    (hΛ : 0 < periodicLambda k (wordOdds k w)) (hS : 0 < wordOdds k w) : 0 < z := by
  have hcanonical := affine_fixed_unique hk hz
  have hpos := canonicalRational_pos hΛ hS
  rw [← hcanonical] at hpos
  exact_mod_cast hpos

/-- The coherent residue family attached directly to a prescribed word. -/
noncomputable def wordResidue {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) (L : ℕ) :
    ZMod (2 ^ L) :=
  periodicResidue hk (wordOdds k w) (wordCorrection k w) L

/-- The global word equation `Λ * z = C` at each finite stage. -/
theorem lambda_mul_wordResidue {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) (L : ℕ) :
    (periodicLambda k (wordOdds k w) : ZMod (2 ^ L)) * wordResidue hk w L =
      (wordCorrection k w : ZMod (2 ^ L)) :=
  lambda_mul_periodicResidue hk _ _ _

/-- Projective compatibility of the word residues. -/
theorem isDyadicCoherent_wordResidue {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) :
    IsDyadicCoherent (wordResidue hk w) :=
  isDyadicCoherent_periodicResidue hk _ _

/-- The two ordinary-integer formulations of the periodic word bridge are
exactly equivalent: affine fixed point and membership in the integer image of
the coherent residue family. -/
theorem exists_int_affine_fixed_iff_exists_int_cast_wordResidue
    {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) :
    (∃ z : ℤ, affineRun k w (z : ℚ) = (z : ℚ)) ↔
      ∃ z : ℤ, ∀ L : ℕ, (z : ZMod (2 ^ L)) = wordResidue hk w L := by
  exact (exists_int_affine_fixed_iff_lambda_dvd_correction k w).trans
    (exists_int_cast_periodicResidue_iff_lambda_dvd hk _ _).symm

/-- With explicit coefficient positivity and at least one odd bit, the same
divisibility criterion characterizes a positive integer affine fixed point. -/
theorem exists_pos_int_affine_fixed_iff_lambda_dvd_correction
    {k : ℕ} (hk : 0 < k) (w : Fin k → Bool)
    (hΛ : 0 < periodicLambda k (wordOdds k w)) (hS : 0 < wordOdds k w) :
    (∃ z : ℤ, 0 < z ∧ affineRun k w (z : ℚ) = (z : ℚ)) ↔
      periodicLambda k (wordOdds k w) ∣ wordCorrection k w := by
  constructor
  · rintro ⟨z, _, hz⟩
    exact (exists_int_affine_fixed_iff_lambda_dvd_correction k w).mp ⟨z, hz⟩
  · intro hdiv
    obtain ⟨z, hz⟩ := (exists_int_affine_fixed_iff_lambda_dvd_correction k w).mpr hdiv
    exact ⟨z, int_affine_fixed_pos hk hz hΛ hS, hz⟩

/-- A concrete obstruction to dropping coefficient positivity: the one-bit
odd word has `S = 1`, coefficient `-1`, correction `1`, and fixed point `-1`. -/
example : affineRun 1 (fun _ => true) (-1 : ℤ) = (-1 : ℤ) := by
  norm_num [affineRun, affineStep]

example : wordOdds 1 (fun _ => true) = 1 ∧
    periodicLambda 1 (wordOdds 1 (fun _ => true)) = -1 ∧
    wordCorrection 1 (fun _ => true) = 1 := by
  norm_num [wordOdds, periodicLambda, wordCorrection]

example : ¬ ∃ z : ℤ, 0 < z ∧
    affineRun 1 (fun _ => true) (z : ℚ) = (z : ℚ) := by
  rintro ⟨z, hzpos, hz⟩
  have hcycle := cycle_equation_of_affine_fixed hz
  norm_num [periodicLambda, wordOdds, wordCorrection] at hcycle
  omega

/-- Degenerate zero-length word: every integer is an affine fixed point and
`0 ∣ 0` holds, so the divisibility theorem does not discard this case. -/
example (z : ℤ) : affineRun 0 (fun i => Fin.elim0 i) (z : ℚ) = (z : ℚ) := rfl
end CollatzFinitaryBridge

namespace CollatzFinitaryBridge
/-!
# Parity realization of an integer affine periodic point

A prescribed branch can differ from the actual parity of an integer.  If it
does, the result has an odd numerator and even denominator.  Every subsequent
prescribed branch preserves this form.  Consequently an affine orbit whose
endpoint is again an integer can never have taken a wrong parity branch.
-/

set_option warningAsError true


/-- A rational written with odd integer numerator and nonzero even integer
 denominator.  No coprimality is needed. -/
def EvenDenominatorForm (x : ℚ) : Prop :=
  ∃ a d : ℤ, Odd a ∧ Even d ∧ d ≠ 0 ∧ x = (a : ℚ) / (d : ℚ)

/-- Both prescribed affine branches preserve the odd/even denominator form. -/
theorem evenDenominatorForm_affineStep {b : Bool} {x : ℚ}
    (h : EvenDenominatorForm x) : EvenDenominatorForm (affineStep b x) := by
  rcases h with ⟨a, d, ha, hd, hd0, rfl⟩
  by_cases hb : b = true
  · subst b
    refine ⟨3 * a + d, 2 * d, ?_, even_two.mul_right d,
      mul_ne_zero (by norm_num) hd0, ?_⟩
    · exact ((show Odd (3 : ℤ) from ⟨1, by norm_num⟩).mul ha).add_even hd
    · simp only [affineStep, ↓reduceIte]
      push_cast
      field_simp
  · have hb' : b = false := Bool.eq_false_of_not_eq_true hb
    subst b
    refine ⟨a, 2 * d, ha, even_two.mul_right d,
      mul_ne_zero (by norm_num) hd0, ?_⟩
    simp only [affineStep, Bool.false_eq_true, ↓reduceIte]
    push_cast
    field_simp

/-- Iterating any prescribed word preserves the denominator obstruction. -/
theorem evenDenominatorForm_affineRun (k : ℕ) (w : Fin k → Bool) {x : ℚ}
    (h : EvenDenominatorForm x) : EvenDenominatorForm (affineRun k w x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
      exact evenDenominatorForm_affineStep (ih (Fin.init w))

/-- An integer cannot have the denominator obstruction. -/
theorem not_evenDenominatorForm_intCast (z : ℤ) :
    ¬ EvenDenominatorForm (z : ℚ) := by
  rintro ⟨a, d, ha, hd, hd0, heq⟩
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hmul : (a : ℚ) = (z : ℚ) * (d : ℚ) := (div_eq_iff hdQ).mp heq.symm
  have hmulZ : a = z * d := by exact_mod_cast hmul
  rw [hmulZ] at ha
  exact (Int.not_even_iff_odd.mpr ha) (hd.mul_left z)

/-- Decompose an affine run into its first branch and the remaining tail. -/
theorem affineRun_succ_head (k : ℕ) (w : Fin (k + 1) → Bool) (z : ℚ) :
    affineRun (k + 1) w z = affineRun k (Fin.tail w) (affineStep (w 0) z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
      change affineStep (w (Fin.last (k + 1)))
          (affineRun (k + 1) (Fin.init w) z) =
        affineStep (Fin.tail w (Fin.last k))
          (affineRun k (Fin.init (Fin.tail w)) (affineStep (w 0) z))
      rw [ih]
      rfl

/-- `true` means that the integer is odd; `false` means that it is even. -/
def MatchesParityBit (b : Bool) (z : ℤ) : Prop := if b then Odd z else Even z

/-- Every prescribed branch is an integer branch with the prescribed parity. -/
def RealizesParityWord : (k : ℕ) → (Fin k → Bool) → ℤ → Prop
  | 0, _, _ => True
  | k + 1, w, z =>
      MatchesParityBit (w 0) z ∧
      ∃ y : ℤ, affineStep (w 0) (z : ℚ) = (y : ℚ) ∧
        RealizesParityWord k (Fin.tail w) y

/-- On an actual odd integer, the odd affine branch is an integer branch. -/
theorem affineStep_true_of_odd {z : ℤ} (hz : Odd z) :
    ∃ y : ℤ, affineStep true (z : ℚ) = (y : ℚ) := by
  have hmod : z % 2 = 1 := Int.odd_iff.mp hz
  have hdiv : (2 : ℤ) ∣ 3 * z + 1 := by omega
  refine ⟨(3 * z + 1) / 2, ?_⟩
  simp only [affineStep, ↓reduceIte]
  rw [Int.cast_div hdiv (by norm_num : ((2 : ℤ) : ℚ) ≠ 0)]
  push_cast
  rfl

/-- On an actual even integer, the even affine branch is an integer branch. -/
theorem affineStep_false_of_even {z : ℤ} (hz : Even z) :
    ∃ y : ℤ, affineStep false (z : ℚ) = (y : ℚ) := by
  have hmod : z % 2 = 0 := Int.even_iff.mp hz
  have hdiv : (2 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero hmod
  refine ⟨z / 2, ?_⟩
  simp only [affineStep, Bool.false_eq_true, ↓reduceIte]
  rw [Int.cast_div hdiv (by norm_num : ((2 : ℤ) : ℚ) ≠ 0)]
  norm_num

/-- Applying the odd branch to an even integer starts the obstruction. -/
theorem evenDenominatorForm_oddStep_of_even {z : ℤ} (hz : Even z) :
    EvenDenominatorForm (affineStep true (z : ℚ)) := by
  have hmod : z % 2 = 0 := Int.even_iff.mp hz
  have ha : Odd (3 * z + 1) := by
    rw [Int.odd_iff]
    omega
  refine ⟨3 * z + 1, 2, ha, even_two, by norm_num, ?_⟩
  simp only [affineStep, ↓reduceIte]
  push_cast
  rfl

/-- Applying the even branch to an odd integer starts the obstruction. -/
theorem evenDenominatorForm_evenStep_of_odd {z : ℤ} (hz : Odd z) :
    EvenDenominatorForm (affineStep false (z : ℚ)) := by
  refine ⟨z, 2, hz, even_two, by norm_num, ?_⟩
  simp only [affineStep, Bool.false_eq_true, ↓reduceIte]
  norm_num

/-- If an affine run starts and ends at integers, every prescribed branch is
the actual parity branch. -/
theorem realizesParityWord_of_affineRun_int (k : ℕ) (w : Fin k → Bool)
    (z zFinal : ℤ) (hfinal : affineRun k w (z : ℚ) = (zFinal : ℚ)) :
    RealizesParityWord k w z := by
  induction k generalizing z zFinal with
  | zero => trivial
  | succ k ih =>
      rw [affineRun_succ_head] at hfinal
      by_cases hb : w 0 = true
      · rw [hb] at hfinal
        by_cases hp : Odd z
        · obtain ⟨y, hy⟩ := affineStep_true_of_odd hp
          have hfinal' : affineRun k (Fin.tail w) (y : ℚ) = (zFinal : ℚ) := by
            rw [← hy]
            exact hfinal
          simp only [RealizesParityWord, MatchesParityBit, hb, ↓reduceIte]
          exact ⟨hp, y, by simpa only [hb] using hy, ih (Fin.tail w) y zFinal hfinal'⟩
        · have he : Even z := Int.not_odd_iff_even.mp hp
          have hform := evenDenominatorForm_affineRun k (Fin.tail w)
            (evenDenominatorForm_oddStep_of_even he)
          rw [hfinal] at hform
          exact (not_evenDenominatorForm_intCast zFinal hform).elim
      · have hb' : w 0 = false := Bool.eq_false_of_not_eq_true hb
        rw [hb'] at hfinal
        by_cases hp : Even z
        · obtain ⟨y, hy⟩ := affineStep_false_of_even hp
          have hfinal' : affineRun k (Fin.tail w) (y : ℚ) = (zFinal : ℚ) := by
            rw [← hy]
            exact hfinal
          simp only [RealizesParityWord, MatchesParityBit, hb', Bool.false_eq_true,
            ↓reduceIte]
          exact ⟨hp, y, by simpa only [hb'] using hy, ih (Fin.tail w) y zFinal hfinal'⟩
        · have ho : Odd z := Int.not_even_iff_odd.mp hp
          have hform := evenDenominatorForm_affineRun k (Fin.tail w)
            (evenDenominatorForm_evenStep_of_odd ho)
          rw [hfinal] at hform
          exact (not_evenDenominatorForm_intCast zFinal hform).elim

/-- In particular, every integer affine periodic point realizes its word. -/
theorem realizesParityWord_of_affine_fixed {k : ℕ} {w : Fin k → Bool} {z : ℤ}
    (hz : affineRun k w (z : ℚ) = (z : ℚ)) : RealizesParityWord k w z :=
  realizesParityWord_of_affineRun_int k w z z hz

/-- The accelerated Collatz map on integers, using parity rather than a
prescribed bit. -/
def integerAcceleratedStep (z : ℤ) : ℤ :=
  if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

/-- The integer accelerated orbit, with time zero equal to the input. -/
def integerAcceleratedOrbit (z : ℤ) (k : ℕ) : ℤ := integerAcceleratedStep^[k] z

@[simp] theorem integerAcceleratedOrbit_zero (z : ℤ) : integerAcceleratedOrbit z 0 = z := rfl

theorem integerAcceleratedOrbit_succ (z : ℤ) (k : ℕ) :
    integerAcceleratedOrbit z (k + 1) = integerAcceleratedOrbit (integerAcceleratedStep z) k :=
  Function.iterate_succ_apply integerAcceleratedStep k z

/-- A word is the actual accelerated parity word when every bit matches the
corresponding integer orbit parity. -/
def IsActualParityWord (k : ℕ) (w : Fin k → Bool) (z : ℤ) : Prop :=
  ∀ i : Fin k, MatchesParityBit (w i) (integerAcceleratedOrbit z i.val)

/-- The actual accelerated step agrees with a prescribed branch whenever the
bit matches the integer parity. -/
theorem cast_integerAcceleratedStep_of_matches {b : Bool} {z : ℤ}
    (hb : MatchesParityBit b z) :
    (integerAcceleratedStep z : ℚ) = affineStep b (z : ℚ) := by
  cases b with
  | false =>
      change Even z at hb
      have hmod : z % 2 = 0 := Int.even_iff.mp hb
      have hdiv : (2 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero hmod
      simp only [integerAcceleratedStep, hmod, ↓reduceIte, affineStep,
        Bool.false_eq_true]
      rw [Int.cast_div hdiv (by norm_num : ((2 : ℤ) : ℚ) ≠ 0)]
      norm_num
  | true =>
      change Odd z at hb
      have hmod1 : z % 2 = 1 := Int.odd_iff.mp hb
      have hmod : ¬ z % 2 = 0 := by omega
      have hdiv : (2 : ℤ) ∣ 3 * z + 1 := by omega
      simp only [integerAcceleratedStep, hmod, ↓reduceIte, affineStep]
      rw [Int.cast_div hdiv (by norm_num : ((2 : ℤ) : ℚ) ≠ 0)]
      push_cast
      rfl

/-- A matching prescribed branch is exactly the actual integer step. -/
theorem integerAcceleratedStep_eq_of_matches {b : Bool} {z y : ℤ}
    (hb : MatchesParityBit b z) (hy : affineStep b (z : ℚ) = (y : ℚ)) :
    integerAcceleratedStep z = y := by
  have hcast := cast_integerAcceleratedStep_of_matches hb
  rw [hy] at hcast
  exact_mod_cast hcast

/-- Realization identifies the rational affine run with the actual integer
accelerated orbit. -/
theorem affineRun_eq_cast_integerOrbit_of_realizes {k : ℕ} {w : Fin k → Bool} {z : ℤ}
    (h : RealizesParityWord k w z) :
    affineRun k w (z : ℚ) = (integerAcceleratedOrbit z k : ℚ) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
      rw [affineRun_succ_head]
      rcases h with ⟨hm, y, hy, hr⟩
      have hstep : integerAcceleratedStep z = y := integerAcceleratedStep_eq_of_matches hm hy
      calc
        affineRun k (Fin.tail w) (affineStep (w 0) (z : ℚ)) =
            affineRun k (Fin.tail w) (y : ℚ) := by rw [hy]
        _ = (integerAcceleratedOrbit y k : ℚ) := ih hr
        _ = (integerAcceleratedOrbit z (k + 1) : ℚ) := by
          rw [integerAcceleratedOrbit_succ, hstep]

/-- Realization gives the actual parity word of the integer accelerated orbit. -/
theorem isActualParityWord_of_realizes {k : ℕ} {w : Fin k → Bool} {z : ℤ}
    (h : RealizesParityWord k w z) : IsActualParityWord k w z := by
  induction k generalizing z with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
      rcases h with ⟨hm, y, hy, hr⟩
      have hstep : integerAcceleratedStep z = y := integerAcceleratedStep_eq_of_matches hm hy
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change MatchesParityBit (w 0) z
        exact hm
      · have ht := ih hr j
        simpa only [Fin.tail, Fin.val_succ, integerAcceleratedOrbit,
          Function.iterate_succ_apply, hstep] using ht

/-- Conversely, the actual parity word gives realization by the affine map. -/
theorem realizesParityWord_of_isActualParityWord {k : ℕ} {w : Fin k → Bool} {z : ℤ}
    (h : IsActualParityWord k w z) : RealizesParityWord k w z := by
  induction k generalizing z with
  | zero => trivial
  | succ k ih =>
      have hm : MatchesParityBit (w 0) z := by
        have hm0 := h 0
        change MatchesParityBit (w 0) z at hm0
        exact hm0
      have htail : IsActualParityWord k (Fin.tail w) (integerAcceleratedStep z) := by
        intro j
        have hj := h j.succ
        simpa only [Fin.tail, Fin.val_succ, integerAcceleratedOrbit,
          Function.iterate_succ_apply] using hj
      exact ⟨hm, integerAcceleratedStep z,
        (cast_integerAcceleratedStep_of_matches hm).symm,
        ih htail⟩

/-- The two formulations of parity realization are equivalent. -/
theorem realizesParityWord_iff_isActualParityWord (k : ℕ) (w : Fin k → Bool) (z : ℤ) :
    RealizesParityWord k w z ↔ IsActualParityWord k w z :=
  ⟨isActualParityWord_of_realizes, realizesParityWord_of_isActualParityWord⟩

/-- An integer affine periodic point is exactly an actual integer accelerated
cycle having the prescribed parity word. -/
theorem affine_fixed_iff_integer_cycle_and_parity {k : ℕ} (w : Fin k → Bool) (z : ℤ) :
    affineRun k w (z : ℚ) = (z : ℚ) ↔
      integerAcceleratedOrbit z k = z ∧ IsActualParityWord k w z := by
  constructor
  · intro hz
    have hr := realizesParityWord_of_affine_fixed hz
    have hrun := affineRun_eq_cast_integerOrbit_of_realizes hr
    rw [hz] at hrun
    have hcycle : integerAcceleratedOrbit z k = z := by exact_mod_cast hrun.symm
    exact ⟨hcycle, isActualParityWord_of_realizes hr⟩
  · rintro ⟨hcycle, hw⟩
    have hr := realizesParityWord_of_isActualParityWord hw
    have hrun := affineRun_eq_cast_integerOrbit_of_realizes hr
    rw [hcycle] at hrun
    exact hrun

/-- Under explicit coefficient positivity, divisibility characterizes a
positive actual integer Collatz cycle with the prescribed parity word. -/
theorem exists_pos_int_cycle_with_parity_iff_lambda_dvd_correction
    {k : ℕ} (hk : 0 < k) (w : Fin k → Bool)
    (hΛ : 0 < periodicLambda k (wordOdds k w)) (hS : 0 < wordOdds k w) :
    (∃ z : ℤ, 0 < z ∧ integerAcceleratedOrbit z k = z ∧ IsActualParityWord k w z) ↔
      periodicLambda k (wordOdds k w) ∣ wordCorrection k w := by
  constructor
  · rintro ⟨z, hzpos, hcycle, hw⟩
    have hz : affineRun k w (z : ℚ) = (z : ℚ) :=
      (affine_fixed_iff_integer_cycle_and_parity w z).mpr ⟨hcycle, hw⟩
    exact (exists_pos_int_affine_fixed_iff_lambda_dvd_correction hk w hΛ hS).mp
      ⟨z, hzpos, hz⟩
  · intro hdiv
    obtain ⟨z, hzpos, hz⟩ :=
      (exists_pos_int_affine_fixed_iff_lambda_dvd_correction hk w hΛ hS).mpr hdiv
    obtain ⟨hcycle, hw⟩ := (affine_fixed_iff_integer_cycle_and_parity w z).mp hz
    exact ⟨z, hzpos, hcycle, hw⟩

/-- The Level 1--3 accelerated map on natural numbers. -/
def natAcceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The natural accelerated orbit. -/
def natAcceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := natAcceleratedStep^[k] n

@[simp] theorem natAcceleratedOrbit_zero (n : ℕ) : natAcceleratedOrbit n 0 = n := rfl

theorem natAcceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    natAcceleratedOrbit n (k + 1) = natAcceleratedOrbit (natAcceleratedStep n) k :=
  Function.iterate_succ_apply natAcceleratedStep k n

/-- The integer and natural accelerated steps agree on natural casts. -/
theorem natCast_natAcceleratedStep (n : ℕ) :
    ((natAcceleratedStep n : ℕ) : ℤ) = integerAcceleratedStep (n : ℤ) := by
  by_cases h : n % 2 = 0
  · have hmod : (n : ℤ) % 2 = 0 := by exact_mod_cast h
    simp only [natAcceleratedStep, h, ↓reduceIte, integerAcceleratedStep, hmod]
    exact Int.natCast_div _ _
  · have hn1 : n % 2 = 1 := by omega
    have hmod : (n : ℤ) % 2 = 1 := by exact_mod_cast hn1
    have hn0 : ¬ (n : ℤ) % 2 = 0 := by omega
    simp only [natAcceleratedStep, h, ↓reduceIte, integerAcceleratedStep, hn0]
    rw [Int.natCast_div]
    norm_cast

/-- The integer and natural accelerated orbits agree on natural casts. -/
theorem natCast_natAcceleratedOrbit (n : ℕ) (k : ℕ) :
    ((natAcceleratedOrbit n k : ℕ) : ℤ) = integerAcceleratedOrbit (n : ℤ) k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      rw [natAcceleratedOrbit_succ, integerAcceleratedOrbit_succ, ih,
        natCast_natAcceleratedStep]

/-- Natural-number form of the positive periodic bridge, matching the map used
in Levels 1--3. -/
theorem exists_pos_nat_cycle_with_parity_iff_lambda_dvd_correction
    {k : ℕ} (hk : 0 < k) (w : Fin k → Bool)
    (hΛ : 0 < periodicLambda k (wordOdds k w)) (hS : 0 < wordOdds k w) :
    (∃ n : ℕ, 0 < n ∧ natAcceleratedOrbit n k = n ∧
      IsActualParityWord k w (n : ℤ)) ↔
        periodicLambda k (wordOdds k w) ∣ wordCorrection k w := by
  constructor
  · rintro ⟨n, hn, hcycle, hw⟩
    have hnZ : 0 < (n : ℤ) := by exact_mod_cast hn
    have hcycleZ : integerAcceleratedOrbit (n : ℤ) k = (n : ℤ) := by
      rw [← natCast_natAcceleratedOrbit]
      exact_mod_cast hcycle
    exact (exists_pos_int_cycle_with_parity_iff_lambda_dvd_correction hk w hΛ hS).mp
      ⟨n, hnZ, hcycleZ, hw⟩
  · intro hdiv
    obtain ⟨z, hz, hcycle, hw⟩ :=
      (exists_pos_int_cycle_with_parity_iff_lambda_dvd_correction hk w hΛ hS).mpr hdiv
    let n := z.natAbs
    have hzn : (n : ℤ) = z := Int.natAbs_of_nonneg (le_of_lt hz)
    have hn : 0 < n := Int.natAbs_pos.mpr (ne_of_gt hz)
    have hcycleZ : integerAcceleratedOrbit (n : ℤ) k = (n : ℤ) := by
      rwa [hzn]
    have hcycleN : natAcceleratedOrbit n k = n := by
      have hcast : ((natAcceleratedOrbit n k : ℕ) : ℤ) = (n : ℤ) := by
        rw [natCast_natAcceleratedOrbit]
        exact hcycleZ
      exact_mod_cast hcast
    have hwN : IsActualParityWord k w (n : ℤ) := by rwa [hzn]
    exact ⟨n, hn, hcycleN, hwN⟩

/-- Direct positive finitary bridge: an actual natural cycle with the word is
equivalent to an ordinary integer having every canonical coherent residue. -/
theorem exists_pos_nat_cycle_with_parity_iff_exists_int_cast_wordResidue
    {k : ℕ} (hk : 0 < k) (w : Fin k → Bool)
    (hΛ : 0 < periodicLambda k (wordOdds k w)) (hS : 0 < wordOdds k w) :
    (∃ n : ℕ, 0 < n ∧ natAcceleratedOrbit n k = n ∧
      IsActualParityWord k w (n : ℤ)) ↔
        ∃ z : ℤ, ∀ L : ℕ, (z : ZMod (2 ^ L)) = wordResidue hk w L := by
  exact (exists_pos_nat_cycle_with_parity_iff_lambda_dvd_correction hk w hΛ hS).trans
    (exists_int_cast_periodicResidue_iff_lambda_dvd hk _ _).symm
end CollatzFinitaryBridge

namespace CollatzLevel4Finitary
/-!
# Level 4: finitary binary programs, carry obstruction, and modal semantics

This autonomous component makes the finitary/natural-image bridge at the level
of binary programs.  A finitary program has only finitely many nonzero bits.
Such programs are exactly the streams `Nat.testBit n`.  The modal equivalence
below is a consequence of that characterization; it is not an inverse
`BoxAsDyadic → BoxPointwise` theorem.

The carry obstruction is also kept separate from dynamics.  A finitary program
has Cesàro frequency tending to zero.  Consequently it cannot be typical with
any nonzero asymptotic frequency.  This arithmetic fact does not imply strict
descent for an arbitrary deterministic dynamical system.
-/

set_option warningAsError true
set_option autoImplicit false


open Filter Function
open scoped Topology BigOperators

/-- A binary program, with its least significant bit at time zero. -/
abbrev Program := ℕ → Bool

/-- The binary program of a natural number. -/
def bitProgram (n : ℕ) : Program := fun k => n.testBit k

/-- The identically zero program. -/
def zeroProgram : Program := fun _ => false

/-- A program is finitary when all its bits from some position onwards vanish. -/
def IsFinitaryProgram (ω : Program) : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ω k = false

/-- Positive finitary programs exclude the unique program represented by zero. -/
def IsPositiveFinitaryProgram (ω : Program) : Prop :=
  IsFinitaryProgram ω ∧ ω ≠ zeroProgram

/-- Code the first `N` bits without arithmetic carries, using bitwise union. -/
def prefixCode (ω : Program) : ℕ → ℕ
  | 0 => 0
  | N + 1 => prefixCode ω N ||| (if ω N = true then 2 ^ N else 0)

@[simp] theorem prefixCode_zero (ω : Program) : prefixCode ω 0 = 0 := rfl

@[simp] theorem bitProgram_zero : bitProgram 0 = zeroProgram := by
  funext k
  exact Nat.zero_testBit k

/-- The coded prefix recovers precisely the bits below its length. -/
theorem testBit_prefixCode (ω : Program) (N k : ℕ) :
    (prefixCode ω N).testBit k = if k < N then ω k else false := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [prefixCode, Nat.testBit_lor, ih]
      have hnew : (if ω N = true then 2 ^ N else 0).testBit k =
          (if ω N = true then decide (N = k) else false) := by
        by_cases hω : ω N = true
        · simp [hω, Nat.testBit_two_pow]
        · simp [hω]
      rw [hnew]
      by_cases hlt : k < N
      · have hne : N ≠ k := by omega
        simp [hlt, Nat.lt_succ_of_lt hlt, hne]
      · by_cases heq : k = N
        · subst k
          simp
        · have hgt : N < k := by omega
          have hne : N ≠ k := by omega
          have hnot : ¬ k < N + 1 := by omega
          simp [hlt, hnot, hne]

/-- Natural-number bit streams are finitary; `Nat.size` is an explicit bound. -/
theorem isFinitaryProgram_bitProgram (n : ℕ) : IsFinitaryProgram (bitProgram n) := by
  refine ⟨n.size, fun k hk => ?_⟩
  apply Nat.testBit_eq_false_of_lt
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by omega) hk)

/-- **Natural-image characterization.**  Finite support is not merely a local
prefix condition: it gives one natural number recovering the entire stream. -/
theorem isFinitaryProgram_iff_exists_bitProgram (ω : Program) :
    IsFinitaryProgram ω ↔ ∃ n : ℕ, bitProgram n = ω := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨prefixCode ω N, ?_⟩
    funext k
    by_cases hk : k < N
    · simp [bitProgram, testBit_prefixCode, hk]
    · have hNk : N ≤ k := by omega
      rw [hN k hNk]
      simp [bitProgram, testBit_prefixCode, hk]
  · rintro ⟨n, rfl⟩
    exact isFinitaryProgram_bitProgram n

/-- Equality of complete bit streams implies equality of their natural codes. -/
theorem bitProgram_injective : Injective bitProgram := by
  intro m n h
  apply Nat.eq_of_testBit_eq
  intro k
  exact congrFun h k

@[simp] theorem bitProgram_eq_zero_iff {n : ℕ} :
    bitProgram n = zeroProgram ↔ n = 0 := by
  constructor
  · intro h
    apply bitProgram_injective
    simpa using h
  · rintro rfl
    exact bitProgram_zero

/-- Positive natural-image characterization used by the pointwise modality. -/
theorem isPositiveFinitaryProgram_iff_exists_bitProgram (ω : Program) :
    IsPositiveFinitaryProgram ω ↔ ∃ n : ℕ, 0 < n ∧ bitProgram n = ω := by
  constructor
  · rintro ⟨hfin, hne⟩
    obtain ⟨n, hn⟩ := (isFinitaryProgram_iff_exists_bitProgram ω).mp hfin
    refine ⟨n, ?_, hn⟩
    by_contra hnpos
    have hn0 : n = 0 := by omega
    subst n
    exact hne (by simpa using hn.symm)
  · rintro ⟨n, hn, rfl⟩
    refine ⟨isFinitaryProgram_bitProgram n, ?_⟩
    intro hzero
    have : n = 0 := bitProgram_eq_zero_iff.mp hzero
    omega

/-- Universal finitary-box truth, with the same positive-input convention as
`BoxPointwise` in Level 3. -/
def BoxFinitary (P : Program → Prop) : Prop :=
  ∀ ω : Program, IsPositiveFinitaryProgram ω → P ω

/-- Pointwise truth on the binary programs of positive natural numbers. -/
def BoxPointwise (P : Program → Prop) : Prop :=
  ∀ n : ℕ, 0 < n → P (bitProgram n)

/-- **Finitary-box/pointwise equivalence.**  The proof is solely the natural
image characterization and involves no asymptotic-density inverse transfer. -/
theorem boxFinitary_iff_boxPointwise (P : Program → Prop) :
    BoxFinitary P ↔ BoxPointwise P := by
  constructor
  · intro h n hn
    exact h (bitProgram n)
      ((isPositiveFinitaryProgram_iff_exists_bitProgram (bitProgram n)).mpr
        ⟨n, hn, rfl⟩)
  · intro h ω hω
    obtain ⟨n, hn, rfl⟩ :=
      (isPositiveFinitaryProgram_iff_exists_bitProgram ω).mp hω
    exact h n hn

/-- A generic adapter for the coherent-2-adic component: any positive
natural-image characterization gives the same modal equivalence. -/
theorem boxFinitary_iff_boxPointwise_of_natImage
    {α : Type*} (encode : ℕ → α) (F : α → Prop)
    (himage : ∀ z : α, F z ↔ ∃ n : ℕ, 0 < n ∧ encode n = z)
    (P : α → Prop) :
    (∀ z : α, F z → P z) ↔ ∀ n : ℕ, 0 < n → P (encode n) := by
  constructor
  · intro h n hn
    exact h (encode n) ((himage (encode n)).mpr ⟨n, hn, rfl⟩)
  · intro h z hz
    obtain ⟨n, hn, rfl⟩ := (himage z).mp hz
    exact h n hn

/-- Excluding zero in `BoxFinitary` is necessary for equivalence with positive
pointwise quantification. -/
theorem all_finitary_box_is_stronger_than_positive_pointwise :
    let P : Program → Prop := fun ω => ω ≠ zeroProgram
    BoxPointwise P ∧ ¬ (∀ ω : Program, IsFinitaryProgram ω → P ω) := by
  dsimp only
  constructor
  · intro n hn hzero
    have : n = 0 := bitProgram_eq_zero_iff.mp hzero
    omega
  · intro h
    exact h zeroProgram ⟨0, fun _ _ => rfl⟩ rfl

/-- Number of true bits in a finite prefix. -/
def trueCount (ω : Program) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if ω k = true then 1 else 0

/-- Finite Cesàro frequency of true bits. -/
noncomputable def cesaroFrequency (ω : Program) (N : ℕ) : ℝ :=
  (trueCount ω N : ℝ) / (N : ℝ)

/-- Typicality at a specified asymptotic frequency. -/
def IsErgodicTypicalAt (ω : Program) (r : ℝ) : Prop :=
  Tendsto (cesaroFrequency ω) atTop (𝓝 r)

/-- Fair-binary-stream typicality, the frequency supplied by Birkhoff for the
fair Bernoulli shift. -/
def IsErgodicTypical (ω : Program) : Prop :=
  IsErgodicTypicalAt ω (1 / 2)

/-- Upper Cesàro frequency below a threshold, as in the Level 1 interface. -/
def HasUpperFrequencyBelow (ω : Program) (θ : ℝ) : Prop :=
  limsup (cesaroFrequency ω) atTop < θ

/-- Beyond a tail of false bits, adding new bits does not change the count. -/
theorem trueCount_eq_of_tail_false {ω : Program} {N M : ℕ} (hNM : N ≤ M)
    (hbound : ∀ k : ℕ, N ≤ k → ω k = false) :
    trueCount ω M = trueCount ω N := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hNM)
  intro k _hkM hkN
  have hNk : N ≤ k := Nat.le_of_not_gt (by simpa using hkN)
  rw [hbound k hNk]
  simp

/-- Finitary support makes the numerator eventually constant. -/
theorem trueCount_eventually_constant_of_finitary {ω : Program}
    (hω : IsFinitaryProgram ω) :
    ∃ C : ℕ, (fun M : ℕ => trueCount ω M) =ᶠ[atTop] fun _ => C := by
  obtain ⟨N, hN⟩ := hω
  refine ⟨trueCount ω N, ?_⟩
  filter_upwards [eventually_ge_atTop N] with M hM
  exact trueCount_eq_of_tail_false hM hN

/-- A finitary frequency is eventually the constant numerator divided by `N`. -/
theorem cesaroFrequency_eventually_eq {ω : Program} (hω : IsFinitaryProgram ω) :
    ∃ C : ℝ, (fun N : ℕ => C / (N : ℝ)) =ᶠ[atTop] cesaroFrequency ω := by
  obtain ⟨C, hC⟩ := trueCount_eventually_constant_of_finitary hω
  refine ⟨(C : ℝ), ?_⟩
  filter_upwards [hC] with M hM
  rw [cesaroFrequency, hM]

/-- The Cesàro frequency of every finitary program tends to zero. -/
theorem tendsto_cesaroFrequency_of_finitary {ω : Program}
    (hω : IsFinitaryProgram ω) : Tendsto (cesaroFrequency ω) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := cesaroFrequency_eventually_eq hω
  exact (tendsto_const_div_atTop_nhds_zero_nat C).congr' hC

/-- Closed limsup formula for a finitary program. -/
theorem limsup_cesaroFrequency_of_finitary {ω : Program}
    (hω : IsFinitaryProgram ω) : limsup (cesaroFrequency ω) atTop = 0 :=
  (tendsto_cesaroFrequency_of_finitary hω).limsup_eq

/-- Finitary programs satisfy every positive upper-frequency threshold. -/
theorem hasUpperFrequencyBelow_of_finitary {ω : Program}
    (hω : IsFinitaryProgram ω) {θ : ℝ} (hθ : 0 < θ) :
    HasUpperFrequencyBelow ω θ := by
  rw [HasUpperFrequencyBelow, limsup_cesaroFrequency_of_finitary hω]
  exact hθ

/-- The carry obstruction at any nonzero target frequency. -/
theorem not_isErgodicTypicalAt_of_finitary {ω : Program}
    (hω : IsFinitaryProgram ω) {r : ℝ} (hr : r ≠ 0) :
    ¬ IsErgodicTypicalAt ω r := by
  intro htyp
  have hzero := tendsto_cesaroFrequency_of_finitary hω
  have heq : r = 0 := tendsto_nhds_unique htyp hzero
  exact hr heq

/-- The exact fair-frequency form of the finitary carry obstruction. -/
def FinitaryCarryObstruction : Prop :=
  ∀ ω : Program, IsFinitaryProgram ω → ¬ IsErgodicTypical ω

/-- Finitary support and fair ergodic typicality are incompatible. -/
theorem finitaryCarryObstruction : FinitaryCarryObstruction := by
  intro ω hω
  exact not_isErgodicTypicalAt_of_finitary hω (by norm_num)

/-- The alternating stream is a concrete fair-typical, non-finitary program. -/
def alternatingProgram : Program := fun k => decide (k % 2 = 0)

@[simp] theorem trueCount_succ (ω : Program) (N : ℕ) :
    trueCount ω (N + 1) = trueCount ω N + (if ω N = true then 1 else 0) := by
  unfold trueCount
  rw [Finset.sum_range_succ]

/-- Exact alternating-prefix count; no approximation is hidden here. -/
theorem trueCount_alternatingProgram (N : ℕ) :
    trueCount alternatingProgram N = N / 2 + N % 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
      match N with
      | 0 => decide
      | 1 => decide
      | N + 2 =>
          rw [show N + 2 = (N + 1) + 1 by omega, trueCount_succ,
            show N + 1 = N + 1 by rfl, trueCount_succ, ih N (by omega)]
          by_cases hN : N % 2 = 0
          · have hN1 : (N + 1) % 2 = 1 := by omega
            simp [alternatingProgram, hN, hN1]
            omega
          · have hN0 : N % 2 = 1 := by omega
            have hN1 : (N + 1) % 2 = 0 := by omega
            simp [alternatingProgram, hN0, hN1]
            omega

/-- The floor-half ratio converges to one half. -/
theorem tendsto_nat_div_two :
    Tendsto (fun N : ℕ => ((N / 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hmod : Tendsto (fun N : ℕ => ((N % 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat (by omega)
  have hlim : Tendsto (fun N : ℕ => (1 - ((N % 2 : ℕ) : ℝ) / (N : ℝ)) / 2)
      atTop (𝓝 ((1 - 0) / 2)) := (tendsto_const_nhds.sub hmod).div_const 2
  have heq : (fun N : ℕ => (1 - ((N % 2 : ℕ) : ℝ) / (N : ℝ)) / 2) =ᶠ[atTop]
      (fun N : ℕ => ((N / 2 : ℕ) : ℝ) / (N : ℝ)) := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hreal : (2 : ℝ) * (N / 2 : ℕ) + (N % 2 : ℕ) = N := by
      exact_mod_cast Nat.div_add_mod N 2
    have hq : ((N / 2 : ℕ) : ℝ) = ((N : ℝ) - ((N % 2 : ℕ) : ℝ)) / 2 := by
      apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
      nlinarith
    rw [hq]
    field_simp
  simpa only [sub_zero] using hlim.congr' heq

/-- The alternating program is ergodic-typical in the precise Cesàro sense. -/
theorem alternating_isErgodicTypical : IsErgodicTypical alternatingProgram := by
  unfold IsErgodicTypical IsErgodicTypicalAt
  have hmod : Tendsto (fun N : ℕ => ((N % 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat (by omega)
  have ht := tendsto_nat_div_two.add hmod
  rw [add_zero] at ht
  exact ht.congr' (Filter.Eventually.of_forall fun N => by
    rw [cesaroFrequency, trueCount_alternatingProgram]
    push_cast
    ring)

/-- Typicality and finitariness are both inhabited, but disjoint. -/
theorem alternating_not_isFinitaryProgram : ¬ IsFinitaryProgram alternatingProgram := by
  intro hfin
  exact finitaryCarryObstruction alternatingProgram hfin alternating_isErgodicTypical

theorem exists_isErgodicTypical_not_isFinitaryProgram :
    ∃ ω : Program, IsErgodicTypical ω ∧ ¬ IsFinitaryProgram ω :=
  ⟨alternatingProgram, alternating_isErgodicTypical, alternating_not_isFinitaryProgram⟩

/-- A generic pointwise threshold-to-descent assertion for a deterministic map
and an arbitrary binary observable.  This is an interface, not a hypothesis
asserted by this file. -/
def PointwiseThresholdDescent (T : ℕ → ℕ) (observable : ℕ → Program) (θ : ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → HasUpperFrequencyBelow (observable n) θ →
    ∃ N : ℕ, 0 < N ∧ T^[N] n < n

/-- Every natural binary program meets the threshold `1`. -/
theorem hasUpperFrequencyBelow_one_bitProgram (n : ℕ) :
    HasUpperFrequencyBelow (bitProgram n) 1 :=
  hasUpperFrequencyBelow_of_finitary (isFinitaryProgram_bitProgram n) (by norm_num)

/-- **No dynamical descent from carry information alone.**  With the identity
map and its natural binary observable, every input has upper frequency zero,
yet no positive iterate strictly descends.  This is a countermodel to the
universal bridge, not a counterexample to a Collatz-specific hypothesis. -/
theorem not_universal_carry_to_pointwiseThresholdDescent :
    ¬ (∀ (T : ℕ → ℕ) (observable : ℕ → Program) (θ : ℝ),
      PointwiseThresholdDescent T observable θ) := by
  intro H
  have hdesc := H id bitProgram 1 2 (by norm_num)
    (hasUpperFrequencyBelow_one_bitProgram 2)
  obtain ⟨N, hN, hlt⟩ := hdesc
  simp only [iterate_id, id_eq] at hlt
  omega

/-- In particular, an inhabited `FinitaryCarryObstruction` is not by itself the
separate low-frequency-to-descent interface required in Level 1. -/
theorem carryObstruction_and_countermodel_to_universal_descent :
    FinitaryCarryObstruction ∧
      ¬ PointwiseThresholdDescent id bitProgram 1 := by
  refine ⟨finitaryCarryObstruction, ?_⟩
  intro hdesc
  obtain ⟨N, hN, hlt⟩ := hdesc 2 (by norm_num)
    (hasUpperFrequencyBelow_one_bitProgram 2)
  simp only [iterate_id, id_eq] at hlt
  omega
end CollatzLevel4Finitary

namespace CollatzLevel4Closure
set_option warningAsError true

/-!
# Level 4 → Level 5: the conditional deterministic closure

This autonomous component keeps the three inputs to the closure separate:

* finite-prefix rigidity supplies a low upper Cesàro frequency;
* `LyapunovDescentHypothesis` converts that frequency statement into an actual
  strict descent of an iterate;
* bounded deterministic orbits and exclusion of nontrivial positive cycles
  force convergence to the accelerated trivial cycle.

No assertion here derives the second input from finitary carry information.
The final theorem has the second input as an explicit argument.  The last
section also gives a concrete counterexample showing why positivity of the
forward orbit cannot be omitted from the deterministic cycle argument.
-/


open Filter Function

/-- The Terras--Lagarias accelerated map: an odd step is immediately halved. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the initial value. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- Number of odd terms among the first `N` accelerated iterates. -/
def oddCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (acceleratedOrbit n k) = true then 1 else 0

/-- The finite Cesàro mean of the accelerated parity observable. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The logarithmic threshold used in the preceding levels. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- The upper Cesàro frequency of odd accelerated steps is below `θ`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < θ

/-- The finite-prefix rigidity interface, not a proved Collatz assertion. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

/-- The separate open implication from low upper frequency to real descent.
The positive time is part of the interface, so time zero cannot satisfy it. -/
def LyapunovDescentHypothesis : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

/-- A natural-valued deterministic orbit has one uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- The orbit reaches `1` at some finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- A positive point having some positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x

/-- Every positive periodic point belongs to the accelerated trivial cycle. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- A bounded deterministic orbit has a repeated value with ordered times. -/
theorem exists_lt_iterate_eq_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (h : BoundedOrbit T n) :
    ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
  obtain ⟨B, hB⟩ := h
  exact Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => T^[k] n) (t := Set.Iic B)
    (fun k => hB k) (Set.finite_Iic B)

/-- A bounded deterministic orbit meets a point of positive period. -/
theorem boundedOrbit_meets_positive_period {T : ℕ → ℕ} {n : ℕ}
    (h : BoundedOrbit T n) :
    ∃ i p : ℕ, 0 < p ∧ T^[p] (T^[i] n) = T^[i] n := by
  obtain ⟨i, j, hij, heq⟩ := exists_lt_iterate_eq_of_boundedOrbit h
  refine ⟨i, j - i, by omega, ?_⟩
  rw [← Function.iterate_add_apply]
  rw [show j - i + i = j by omega, heq]

/-- Boundedness and exclusion of nontrivial positive cycles force a positive
orbit to reach `1`.  No probability or compactness argument is involved. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  have htriv := hcycles (T^[i] n) ⟨hi, p, hp, hper⟩
  rcases htriv with hone | htwo'
  · exact ⟨i, hone⟩
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', htwo']
    exact htwo

/-- Reaching `1` needs no hypothesis when the initial value is already `1`. -/
theorem reachesOne_one (T : ℕ → ℕ) : ReachesOne T 1 := ⟨0, rfl⟩

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- Reaching a point with bounded orbit bounds the whole orbit, including the
finite prefix before that point. -/
theorem boundedOrbit_of_reaches_bounded {T : ℕ → ℕ} {n m : ℕ}
    (hreach : ∃ k : ℕ, T^[k] n = m) (hm : BoundedOrbit T m) :
    BoundedOrbit T n := by
  obtain ⟨k, hk⟩ := hreach
  obtain ⟨B, hB⟩ := hm
  refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
  by_cases hj : j < k
  · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
        (Finset.mem_range.mpr hj)
    omega
  · have hdecomp : j = (j - k) + k := by omega
    rw [hdecomp, Function.iterate_add_apply, hk]
    exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Positive accelerated inputs remain positive. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- The two points of the accelerated trivial cycle have positive period. -/
theorem positivePeriodicPoint_one : PositivePeriodicPoint acceleratedStep 1 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The other representative of the accelerated trivial cycle. -/
theorem positivePeriodicPoint_two : PositivePeriodicPoint acceleratedStep 2 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Reaching `1` is sufficient for accelerated-orbit boundedness. -/
theorem boundedOrbit_of_reachesOne {n : ℕ}
    (h : ReachesOne acceleratedStep n) : BoundedOrbit acceleratedStep n :=
  boundedOrbit_of_reaches_bounded h accelerated_one_bounded

/-- Well-founded descent gives boundedness.  This theorem takes actual strict
iterate descent as an input; it does not infer it from a Cesàro inequality. -/
theorem boundedOrbit_of_descent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1)
    (hdesc : ∀ n : ℕ, 1 < n → ∃ k : ℕ, T^[k] n < n) :
    ∀ n : ℕ, 0 < n → BoundedOrbit T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hk⟩ := hdesc n hnlt
      have hkpos : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := by omega
        subst k
        simp at hk
      have hpos_iter : ∀ j : ℕ, 0 < T^[j] n := by
        intro j
        induction j with
        | zero => simpa using hn
        | succ j ihj =>
            rw [Function.iterate_succ_apply']
            exact hpos _ ihj
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (hpos_iter k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        have hb := hB (j - k)
        rw [hdecomp, Function.iterate_add_apply]
        omega

/-- Conditional boundedness for the accelerated map from strict descent. -/
theorem collatz_bounded_of_descent
    (hdesc : ∀ n : ℕ, 1 < n → ∃ k : ℕ, acceleratedStep^[k] n < n) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_descent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded hdesc

/-- Rigidity and the separate Lyapunov interface yield positive-time strict
 descent.  The second argument is indispensable to this implication. -/
theorem strictDescent_of_rigidity_and_lyapunov
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 1 < n → ∃ N : ℕ, 0 < N ∧ acceleratedStep^[N] n < n := by
  intro n hn
  obtain ⟨N, hN, hdesc⟩ := hD n hn (hR.below_threshold n hn)
  exact ⟨N, hN, hdesc⟩

/-- Conditional boundedness with both open Level 1/Level 4 interfaces visible. -/
theorem collatz_bounded_of_diophantine_rigidity_and_descent
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) :
    EveryPositiveOrbitBounded acceleratedStep := by
  apply collatz_bounded_of_descent
  intro n hn
  obtain ⟨N, _hN, hdesc⟩ := strictDescent_of_rigidity_and_lyapunov hR hD n hn
  exact ⟨N, hdesc⟩

/-- The Level 3 boundedness hypothesis for the accelerated map. -/
def NoDivergentOrbitHypothesis : Prop := EveryPositiveOrbitBounded acceleratedStep

/-- Deterministic Level 5 closure from boundedness and cycle exclusion. -/
theorem reachesOne_of_noDivergentOrbitHypothesis
    (hb : NoDivergentOrbitHypothesis)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) hn (hb n hn) hcycles acceleratedStep_two

/-- Under the trivial-cycle classification, global boundedness and reaching
`1` are equivalent. -/
theorem noDivergent_iff_reachesOne
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    NoDivergentOrbitHypothesis ↔
      ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  constructor
  · exact fun hb => reachesOne_of_noDivergentOrbitHypothesis hb hcycles
  · intro h n hn
    exact boundedOrbit_of_reachesOne (h n hn)

/-- **Conditional Level 4 → Level 5 closure.**  Finite-prefix rigidity alone
is not the premise: actual Lyapunov descent is supplied separately, and cycle
exclusion is used only after boundedness has been established. -/
theorem reachesOne_of_rigidity_and_lyapunov_and_cycles
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  exact reachesOne_of_noDivergentOrbitHypothesis
    (collatz_bounded_of_diophantine_rigidity_and_descent hR hD) hcycles

/-- A packaged interface for integration.  The three fields deliberately do
not include a proof that carry control implies `lyapunovDescent`. -/
structure Level4ToLevel5Hypotheses : Prop where
  rigidity : DiophantineFinitePrefixRigidity
  lyapunovDescent : LyapunovDescentHypothesis
  onlyTrivialCycles : OnlyTrivialPositiveCycles acceleratedStep

/-- Packaged form of the conditional closure, with no hidden custom axioms. -/
theorem reachesOne_of_level4ToLevel5Hypotheses
    (h : Level4ToLevel5Hypotheses) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n :=
  reachesOne_of_rigidity_and_lyapunov_and_cycles
    h.rigidity h.lyapunovDescent h.onlyTrivialCycles

/-!
## A degenerate-orbit counterexample

The following map preserves the `1 ↔ 2` cycle but sends every other input to
zero.  Its orbit from `3` is bounded and its positive periodic points are
precisely the permitted trivial-cycle points.  Nevertheless it never reaches
`1` from `3`.  Thus `iterate_pos`/positivity is not decorative in
`reachesOne_of_boundedOrbit`.
-/

/-- A map with the permitted `1 ↔ 2` cycle and a zero-collapse orbit. -/
def zeroCollapseStep (n : ℕ) : ℕ :=
  if n = 1 then 2 else if n = 2 then 1 else 0

@[simp] theorem zeroCollapseStep_zero : zeroCollapseStep 0 = 0 := by
  norm_num [zeroCollapseStep]

@[simp] theorem zeroCollapseStep_two : zeroCollapseStep 2 = 1 := by
  norm_num [zeroCollapseStep]

@[simp] theorem zeroCollapseStep_three : zeroCollapseStep 3 = 0 := by
  norm_num [zeroCollapseStep]

/-- Once this map reaches zero it remains there. -/
theorem zeroCollapseStep_iterate_zero (k : ℕ) :
    zeroCollapseStep^[k] 0 = 0 := by
  have hfix : Function.IsFixedPt zeroCollapseStep 0 := zeroCollapseStep_zero
  exact hfix.iterate k

/-- A positive iterate after a zero-collapse step is zero. -/
theorem zeroCollapseStep_iterate_of_step_eq_zero {x p : ℕ}
    (hx : zeroCollapseStep x = 0) (hp : 0 < p) :
    zeroCollapseStep^[p] x = 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [Function.iterate_succ_apply, hx, zeroCollapseStep_iterate_zero]

/-- The only positive periodic points of `zeroCollapseStep` are `1` and `2`. -/
theorem zeroCollapseStep_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles zeroCollapseStep := by
  intro x hx
  by_cases hx1 : x = 1
  · exact Or.inl hx1
  by_cases hx2 : x = 2
  · exact Or.inr hx2
  exfalso
  obtain ⟨hxpos, p, hp, hper⟩ := hx
  have hstep : zeroCollapseStep x = 0 := by simp [zeroCollapseStep, hx1, hx2]
  have hzero := zeroCollapseStep_iterate_of_step_eq_zero hstep hp
  rw [hper] at hzero
  omega

/-- The orbit from `3` is bounded by `3`. -/
theorem zeroCollapseStep_bounded_three : BoundedOrbit zeroCollapseStep 3 := by
  refine ⟨3, fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k =>
      rw [Function.iterate_succ_apply, zeroCollapseStep_three,
        zeroCollapseStep_iterate_zero]
      omega

/-- The zero-collapse orbit from `3` never reaches `1`. -/
theorem zeroCollapseStep_not_reachesOne_three :
    ¬ ReachesOne zeroCollapseStep 3 := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => norm_num at hk
  | succ k =>
      rw [Function.iterate_succ_apply, zeroCollapseStep_three,
        zeroCollapseStep_iterate_zero] at hk
      norm_num at hk

/-- Boundedness, trivial positive cycles, and `T 2 = 1` without positivity do
not imply reaching one. -/
theorem bounded_cycles_without_positivity_do_not_imply_reachesOne :
    BoundedOrbit zeroCollapseStep 3 ∧
      OnlyTrivialPositiveCycles zeroCollapseStep ∧
      zeroCollapseStep 2 = 1 ∧
      ¬ ReachesOne zeroCollapseStep 3 :=
  ⟨zeroCollapseStep_bounded_three, zeroCollapseStep_onlyTrivialPositiveCycles,
    zeroCollapseStep_two, zeroCollapseStep_not_reachesOne_three⟩
end CollatzLevel4Closure

namespace CollatzLevel4Audit
/-!
# Independent audit of the Level 4 finitary 2-adic bridge

This autonomous file records countermodels for strengthenings which are not
valid. It proves no Collatz conjecture and introduces no axioms.
-/


set_option autoImplicit false
set_option warningAsError true

/-- A proposed finitary test which inspects just one, existentially chosen,
residue. The ambient family need not even be coherent. -/
def WeakFinitary (z : ∀ k : ℕ, ZMod (2 ^ k)) : Prop :=
  ∃ L n : ℕ, z L = (n : ZMod (2 ^ L))

/-- At level zero the modulus is `2^0 = 1`, so every comparison is trivial. -/
theorem level_zero_comparison_trivial (z : ∀ k : ℕ, ZMod (2 ^ k)) (n : ℕ) :
    z 0 = (n : ZMod (2 ^ 0)) := by
  have hsub : Subsingleton (ZMod (2 ^ 0)) := by
    rw [pow_zero]
    infer_instance
  exact hsub.elim _ _

/-- Consequently the one-level existential test classifies every family as
finitary. A nat-image characterization must use all levels (or unbounded
levels), not one arbitrary level and certainly not `L = 0`. -/
theorem weakFinitary_every (z : ∀ k : ℕ, ZMod (2 ^ k)) : WeakFinitary z := by
  exact ⟨0, 0, level_zero_comparison_trivial z 0⟩

/-- The natural numbers `0` and `2^L` have the same residue at level `L`. -/
theorem zero_eq_twoPow_at_level (L : ℕ) :
    ((0 : ℕ) : ZMod (2 ^ L)) = ((2 ^ L : ℕ) : ZMod (2 ^ L)) := by
  simp

/-- They nevertheless have different residues at the next level. -/
theorem zero_ne_twoPow_at_next_level (L : ℕ) :
    ((0 : ℕ) : ZMod (2 ^ (L + 1))) ≠ ((2 ^ L : ℕ) : ZMod (2 ^ (L + 1))) := by
  intro h
  have hzero : ((2 ^ L : ℕ) : ZMod (2 ^ (L + 1))) = 0 := by
    simpa using h.symm
  have hdvd : 2 ^ (L + 1) ∣ 2 ^ L :=
    (ZMod.natCast_eq_zero_iff (2 ^ L) (2 ^ (L + 1))).1 hzero
  have hpos : 0 < 2 ^ L := by positivity
  have hle := Nat.le_of_dvd hpos hdvd
  rw [pow_succ] at hle
  omega

/-- Equality at a prescribed level does not propagate upwards. -/
theorem one_level_comparison_cannot_determine_next (L : ℕ) :
    (((0 : ℕ) : ZMod (2 ^ L)) = ((2 ^ L : ℕ) : ZMod (2 ^ L))) ∧
    (((0 : ℕ) : ZMod (2 ^ (L + 1))) ≠ ((2 ^ L : ℕ) : ZMod (2 ^ (L + 1)))) :=
  ⟨zero_eq_twoPow_at_level L, zero_ne_twoPow_at_next_level L⟩

/-- The correction recurrence for an all-odd prefix, exactly as in the finite
Euler identity: at time `i`, `C' = 3C + 2^i`. -/
def allOddCorrectionZ : ℕ → ℤ
  | 0 => 0
  | k + 1 => 3 * allOddCorrectionZ k + 2 ^ k

@[simp] theorem allOddCorrectionZ_zero : allOddCorrectionZ 0 = 0 := rfl

@[simp] theorem allOddCorrectionZ_succ (k : ℕ) :
    allOddCorrectionZ (k + 1) = 3 * allOddCorrectionZ k + 2 ^ k := rfl

/-- The length-two all-odd word has `S = 2` and `C = 5`. -/
theorem allOddCorrectionZ_two : allOddCorrectionZ 2 = 5 := by
  norm_num [allOddCorrectionZ]

/-- Positive odd count alone does not imply positivity of
`Λ = 2^k - 3^S`. -/
theorem oddCount_pos_does_not_force_lambda_pos :
    ∃ k S : ℕ, 0 < S ∧ (2 : ℤ) ^ k - 3 ^ S < 0 := by
  exact ⟨2, 2, by norm_num, by norm_num⟩

/-- For the length-two all-odd word, the global cycle equation has the unique
rational solution `z = -1`. -/
theorem allOdd_rational_state_iff (z : ℚ) :
    ((2 : ℚ) ^ 2 - 3 ^ 2) * z = (allOddCorrectionZ 2 : ℚ) ↔ z = -1 := by
  norm_num [allOddCorrectionZ]
  constructor <;> intro h <;> linarith

/-- In particular, a periodic parity word with positive odd count need not
represent a positive rational (let alone a positive natural) state. -/
theorem allOdd_no_positive_rational_state :
    ¬ ∃ z : ℚ, 0 < z ∧
      ((2 : ℚ) ^ 2 - 3 ^ 2) * z = (allOddCorrectionZ 2 : ℚ) := by
  rintro ⟨z, hz, heq⟩
  have hzneg : z = -1 := (allOdd_rational_state_iff z).1 heq
  linarith

/-- A positive `Λ` yields a positive rational quotient when `C > 0`, but it
need not yield an integer: the length-three word with one odd step at time zero
has `Λ = 5` and `C = 1`, hence state `1/5`. -/
theorem positive_lambda_rational_state_need_not_be_integral :
    ∃ k S : ℕ, ∃ C z : ℚ, 0 < C ∧ 0 < (2 : ℚ) ^ k - 3 ^ S ∧
      ((2 : ℚ) ^ k - 3 ^ S) * z = C ∧ z ∉ Set.range (fun n : ℕ => (n : ℚ)) := by
  refine ⟨3, 1, 1, 1 / 5, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨n, hn⟩
  norm_num at hn
  have hmul : (5 : ℚ) * n = 1 := by linarith
  have hint : 5 * n = 1 := by exact_mod_cast hmul
  omega

/-- Boundedness of a deterministic natural-valued orbit. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Reaching one at a finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- Every positive periodic point is one of the two trivial Collatz points. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, (0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x) → x = 1 ∨ x = 2

/-- Actual finite descent, the conclusion supplied separately by the Level 1
Lyapunov-descent interface. -/
def HasFiniteDescent (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n < n

/-- The successor dynamics used as a countermodel below. -/
def successorDynamics (n : ℕ) : ℕ := n + 1

@[simp] theorem iterate_successorDynamics (n k : ℕ) :
    successorDynamics^[k] n = n + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl

/-- The successor dynamics has no positive periodic point at all, so its cycle
exclusion property holds vacuously. -/
theorem successorDynamics_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles successorDynamics := by
  intro x hx
  obtain ⟨p, hp, hperiod⟩ := hx.2
  rw [iterate_successorDynamics] at hperiod
  omega

/-- No successor orbit ever descends below its initial value. -/
theorem successorDynamics_no_descent (n : ℕ) :
    ¬ HasFiniteDescent successorDynamics n := by
  rintro ⟨k, hk⟩
  rw [iterate_successorDynamics] at hk
  omega

/-- The successor orbit of `2` is unbounded. -/
theorem successorDynamics_two_unbounded :
    ¬ BoundedOrbit successorDynamics 2 := by
  rintro ⟨B, hB⟩
  have h := hB (B + 1)
  rw [iterate_successorDynamics] at h
  omega

/-- The successor orbit of `2` never reaches one. -/
theorem successorDynamics_two_not_reachesOne :
    ¬ ReachesOne successorDynamics 2 := by
  rintro ⟨k, hk⟩
  rw [iterate_successorDynamics] at hk
  omega

/-- Cycle exclusion on its own cannot replace the separate descent and
boundedness inputs in the Level 4 to Level 5 closure. -/
theorem cycle_exclusion_alone_is_insufficient :
    ∃ T : ℕ → ℕ, OnlyTrivialPositiveCycles T ∧
      ¬ HasFiniteDescent T 2 ∧ ¬ BoundedOrbit T 2 ∧ ¬ ReachesOne T 2 := by
  exact ⟨successorDynamics, successorDynamics_onlyTrivialPositiveCycles,
    successorDynamics_no_descent 2, successorDynamics_two_unbounded,
    successorDynamics_two_not_reachesOne⟩

/-! ### A quantitative low-frequency countermodel to automatic descent -/

open Function Filter Finset
open scoped Topology BigOperators

/-- The parity observable of a deterministic orbit, as a real number. -/
noncomputable def orbitOddReal (T : ℕ → ℕ) (n : ℕ) (k : ℕ) : ℝ :=
  if (T^[k] n) % 2 = 1 then 1 else 0

/-- The average of the first `N` values of a real sequence. -/
noncomputable def prefixAverage (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ k ∈ range N, f k) / N

private lemma sum_range_mul_period (f : ℕ → ℝ) {m : ℕ}
    (hf : Periodic f m) : ∀ q : ℕ,
      (∑ k ∈ range (q * m), f k) = q * (∑ k ∈ range m, f k)
  | 0 => by simp
  | q + 1 => by
      rw [Nat.succ_mul, sum_range_add, sum_range_mul_period f hf q]
      have hshift : (∑ k ∈ range m, f (q * m + k)) = ∑ k ∈ range m, f k := by
        apply sum_congr rfl
        intro k hk
        have hp := hf.nsmul q
        simpa [nsmul_eq_mul, Nat.add_comm] using hp k
      rw [hshift]
      push_cast
      ring

private lemma sum_range_div_mod_period (f : ℕ → ℝ) {m : ℕ}
    (hf : Periodic f m) (N : ℕ) :
    (∑ k ∈ range N, f k) =
      (N / m : ℕ) * (∑ k ∈ range m, f k) + ∑ k ∈ range (N % m), f k := by
  conv_lhs => rw [← Nat.div_add_mod N m]
  rw [Nat.mul_comm m (N / m), sum_range_add, sum_range_mul_period f hf]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hp := hf.nsmul (N / m)
  simpa [nsmul_eq_mul, Nat.add_comm] using hp k

private lemma tendsto_nat_div_ratio {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ => ((N / m : ℕ) : ℝ) / N) atTop (𝓝 (1 / m)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hmod := tendsto_mod_div_atTop_nhds_zero_nat hm
  have hlim : Tendsto (fun N : ℕ => (1 - ((N % m : ℕ) : ℝ) / N) / m)
      atTop (𝓝 ((1 - 0) / m)) :=
    (tendsto_const_nhds.sub hmod).div_const (m : ℝ)
  simpa only [sub_zero] using hlim.congr' (by
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hreal : (m : ℝ) * (N / m : ℕ) + (N % m : ℕ) = N := by
      exact_mod_cast Nat.div_add_mod N m
    have hq : ((N / m : ℕ) : ℝ) = ((N : ℝ) - (N % m : ℕ)) / m := by
      apply (eq_div_iff hm0).2
      nlinarith
    rw [hq]
    field_simp)

/-- A nonnegative periodic sequence has a Cesàro limit equal to its average
over one period. -/
theorem tendsto_prefixAverage_of_periodic {f : ℕ → ℝ} {m : ℕ}
    (hm : 0 < m) (hf : Periodic f m) (hf0 : ∀ k, 0 ≤ f k) :
    Tendsto (prefixAverage f) atTop
      (𝓝 ((∑ k ∈ range m, f k) / m)) := by
  let S : ℝ := ∑ k ∈ range m, f k
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => hf0 k
  have hrem0 : ∀ᶠ N : ℕ in atTop,
      0 ≤ ∑ k ∈ range (N % m), f k :=
    .of_forall fun N => sum_nonneg fun k _ => hf0 k
  have hremB : ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ range (N % m), f k) ≤ S := by
    filter_upwards [] with N
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_range] at hk ⊢
      exact hk.trans (Nat.mod_lt N hm)
    · intro k hk hkm
      exact hf0 k
  have hrem : Tendsto (fun N : ℕ => (∑ k ∈ range (N % m), f k) / N)
      atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hrem0 hremB tendsto_natCast_atTop_atTop
  have hmain := (tendsto_nat_div_ratio hm).const_mul S
  have hadd := hmain.add hrem
  have heq : prefixAverage f = fun N : ℕ =>
      S * (((N / m : ℕ) : ℝ) / N) + (∑ k ∈ range (N % m), f k) / N := by
    funext N
    unfold prefixAverage
    rw [sum_range_div_mod_period f hf N]
    ring
  rw [heq]
  convert hadd using 1
  simp [S, div_eq_mul_inv, mul_comm]

/-- Successor parity alternates with period two. -/
theorem successorOdd_periodic (n : ℕ) :
    Periodic (orbitOddReal successorDynamics n) 2 := by
  intro k
  unfold orbitOddReal
  rw [iterate_successorDynamics, iterate_successorDynamics]
  have hmod : (n + (k + 2)) % 2 = (n + k) % 2 := by omega
  rw [hmod]

/-- One of the first two successor-parity bits is odd and the other even. -/
theorem successorOdd_sum_two (n : ℕ) :
    (∑ k ∈ range 2, orbitOddReal successorDynamics n k) = 1 := by
  have hpair : orbitOddReal successorDynamics n 0 +
      orbitOddReal successorDynamics n 1 = 1 := by
    unfold orbitOddReal
    simp only [iterate_successorDynamics, add_zero]
    by_cases h : n % 2 = 1
    · have hn : (n + 1) % 2 = 0 := by omega
      simp [h, hn]
    · have hn0 : n % 2 = 0 := by omega
      have hn1 : (n + 1) % 2 = 1 := by omega
      simp [h, hn1]
  simpa [Finset.sum_range_succ, add_assoc] using hpair

/-- Every successor orbit has odd-frequency Cesàro limit `1/2`. -/
theorem successorOdd_tendsto (n : ℕ) :
    Tendsto (prefixAverage (orbitOddReal successorDynamics n)) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  have h := tendsto_prefixAverage_of_periodic
    (f := orbitOddReal successorDynamics n) (m := 2) (by omega)
    (successorOdd_periodic n) (fun k => by
      unfold orbitOddReal
      split_ifs <;> norm_num)
  rw [successorOdd_sum_two] at h
  norm_num at h
  exact h

/-- The upper Cesàro frequency is therefore exactly `1/2`. -/
theorem successorOdd_limsup (n : ℕ) :
    limsup (prefixAverage (orbitOddReal successorDynamics n)) atTop = 1 / 2 :=
  (successorOdd_tendsto n).limsup_eq

/-- The same critical frequency as Levels 1 and 4. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- The numerical comparison `1/2 < log 2 / log 3`. -/
theorem half_lt_thetaCrit : (1 / 2 : ℝ) < thetaCrit := by
  have h34 : Real.log 3 < Real.log 4 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    calc
      Real.log 4 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
      _ = (2 : ℕ) * Real.log 2 := Real.log_pow 2 2
      _ = 2 * Real.log 2 := by norm_num
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [thetaCrit, lt_div_iff₀ hlog3]
  rw [h4] at h34
  linarith

/-- Low upper Cesàro frequency for a deterministic orbit. -/
def HasOddFrequencyLimSupBelow (T : ℕ → ℕ) (n : ℕ) (θ : ℝ) : Prop :=
  limsup (prefixAverage (orbitOddReal T n)) atTop < θ

/-- Every successor orbit satisfies the low-frequency threshold. -/
theorem successorDynamics_low_frequency (n : ℕ) :
    HasOddFrequencyLimSupBelow successorDynamics n thetaCrit := by
  rw [HasOddFrequencyLimSupBelow, successorOdd_limsup]
  exact half_lt_thetaCrit

/-- Even the conjunction of low upper Cesàro frequency and complete exclusion
of positive cycles does not imply actual descent. The separate Lyapunov
hypothesis is therefore indispensable in any general closure theorem. -/
theorem low_frequency_and_cycle_exclusion_do_not_imply_descent :
    HasOddFrequencyLimSupBelow successorDynamics 2 thetaCrit ∧
      OnlyTrivialPositiveCycles successorDynamics ∧
      ¬ HasFiniteDescent successorDynamics 2 := by
  exact ⟨successorDynamics_low_frequency 2,
    successorDynamics_onlyTrivialPositiveCycles, successorDynamics_no_descent 2⟩

/-- The accelerated Collatz map, used only to distinguish its parity vector
from the ordinary binary expansion in the finitary-program component. -/
def collatzAcceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- One bit of the accelerated Collatz parity vector. -/
def acceleratedParityBit (n k : ℕ) : Bool :=
  decide ((collatzAcceleratedStep^[k] n) % 2 = 1)

/-- Base-two digits and accelerated Collatz parity bits are different already
at the trivial cycle: at time two the latter is odd again, while `1` has no
binary digit at index two. -/
theorem binary_digits_are_not_accelerated_parityVector :
    acceleratedParityBit 1 2 = true ∧ Nat.testBit 1 2 = false := by
  constructor
  · norm_num [acceleratedParityBit, collatzAcceleratedStep,
      Function.iterate_succ_apply']
  · decide

/-- Positive pointwise semantics does not include a requirement at zero. -/
def BoxPointwise (P : ℕ → Prop) : Prop := ∀ n : ℕ, 0 < n → P n

/-- A finitary modal quantifier ranging over *all* natural images includes zero. -/
def BoxAllNat (P : ℕ → Prop) : Prop := ∀ n : ℕ, P n

/-- If finitary programs are allowed to be the image of zero, an unrestricted
`BoxFinitary` is not equivalent to positive-only `BoxPointwise`: positivity of
the representing natural is necessary, or `P 0` must separately hold. -/
theorem positive_pointwise_not_all_nat :
    BoxPointwise (fun n => n ≠ 0) ∧ ¬ BoxAllNat (fun n => n ≠ 0) := by
  constructor
  · intro n hn
    omega
  · intro h
    exact h 0 rfl

/-- The length-`k` dyadic block from Levels 2 and 3. -/
def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- Quantitative dyadic-box semantics. -/
def BoxQuantDyadic (k : ℕ) (p : ℝ) (P : ℕ → Prop) : Prop := by
  classical
  exact p ≤ ((dyadicBlock k).filter P).card / (2 ^ k : ℝ)

/-- Asymptotic dyadic density one. -/
def BoxAsDyadic (P : ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p P

lemma dyadicBlock_eq_image (k : ℕ) :
    dyadicBlock k = (Finset.range (2 ^ k)).image (fun r => 2 ^ k + r) := by
  ext n
  simp only [dyadicBlock, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨n - 2 ^ k, by omega, by omega⟩
  · rintro ⟨r, hr, rfl⟩
    rw [Nat.pow_succ]
    omega

@[simp] theorem card_dyadicBlock (k : ℕ) : (dyadicBlock k).card = 2 ^ k := by
  rw [dyadicBlock_eq_image, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b h
    change 2 ^ k + a = 2 ^ k + b at h
    omega

lemma one_le_of_mem_dyadicBlock {k n : ℕ} (hn : n ∈ dyadicBlock k) : 1 ≤ n := by
  have hlo : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
  have hpow : 0 < 2 ^ k := pow_pos (by omega) k
  omega

lemma lower_le_of_mem_dyadicBlock {k n : ℕ} (hn : n ∈ dyadicBlock k) :
    2 ^ k ≤ n :=
  (Finset.mem_Ico.mp hn).1

/-- A predicate true throughout a dyadic block has proportion one. -/
lemma boxQuantDyadic_of_forall {k : ℕ} {p : ℝ} {P : ℕ → Prop}
    (hp : p ≤ 1) (hP : ∀ n ∈ dyadicBlock k, P n) :
    BoxQuantDyadic k p P := by
  classical
  rw [BoxQuantDyadic, Finset.filter_eq_self.mpr hP, card_dyadicBlock]
  simpa [Nat.cast_pow] using hp

/-- Pointwise truth implies asymptotic dyadic density one. -/
theorem boxAsDyadic_of_boxPointwise {P : ℕ → Prop}
    (hP : BoxPointwise P) : BoxAsDyadic P := by
  intro p hp
  exact ⟨0, fun k _ => boxQuantDyadic_of_forall hp.le
    (fun n hn => hP n (one_le_of_mem_dyadicBlock hn))⟩

/-- From scale two onwards, no member of a dyadic block equals two. -/
lemma ne_two_of_mem_dyadicBlock {k n : ℕ} (hk : 2 ≤ k)
    (hn : n ∈ dyadicBlock k) : n ≠ 2 := by
  have hlo := lower_le_of_mem_dyadicBlock hn
  have hpow : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  norm_num at hpow
  omega

/-- A concrete asymptotic dyadic density-one predicate which fails at `2`. -/
theorem boxAsDyadic_ne_two : BoxAsDyadic (fun n => n ≠ 2) := by
  intro p hp
  refine ⟨2, fun k hk => boxQuantDyadic_of_forall hp.le ?_⟩
  intro n hn
  exact ne_two_of_mem_dyadicBlock hk hn

theorem not_boxPointwise_ne_two : ¬ BoxPointwise (fun n => n ≠ 2) := by
  intro h
  exact h 2 (by omega) rfl

/-- No universal inverse `BoxAsDyadic → BoxPointwise` is available. -/
theorem not_universal_boxPointwise_transfer :
    ¬ (∀ P : ℕ → Prop, BoxAsDyadic P → BoxPointwise P) := by
  intro H
  exact not_boxPointwise_ne_two (H _ boxAsDyadic_ne_two)

end CollatzLevel4Audit

open Filter
open scoped Topology

/-- One-step projection in the projective tower. -/
abbrev proj2Adic (k : ℕ) : ZMod (2 ^ (k + 1)) →+* ZMod (2 ^ k) :=
  CollatzTwoAdicFinitary.proj2Adic (Nat.le_succ k)

/-- The explicit Euler–Lagarias residue with argument order `k`, `w`. -/
noncomputable abbrev eulerLagariasResidue (k : ℕ) (w : ℕ → Bool) : ZMod (2 ^ k) :=
  CollatzTwoAdicFinitary.eulerLagariasResidue w k

/-- Number of odd bits in the first `k` entries. -/
abbrev oddPrefixCount (k : ℕ) (w : ℕ → Bool) : ℕ :=
  CollatzTwoAdicFinitary.wordOdds w k

/-- Böhm–Sontacchi correction of a finite prefix of an infinite stream. -/
abbrev cycleCorrectionPrefix (k : ℕ) (w : ℕ → Bool) : ℕ :=
  CollatzTwoAdicFinitary.wordCorrection w k

/-- Coherent 2-adic integers as a full inverse-limit subtype. -/
abbrev Coherent2AdicInt := CollatzFinitaryBridge.Coherent2AdicInt

/-- Canonical diagonal natural image. -/
abbrev natTo2Adic (n : ℕ) : Coherent2AdicInt := CollatzFinitaryBridge.natTo2Adic n

/-- Canonical diagonal integer image. -/
def intTo2Adic (z : ℤ) : Coherent2AdicInt where
  residue _ := (z : ZMod (2 ^ _))
  coherent h := by
    exact map_intCast (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ _))) z

/-- The coherent accelerated step. -/
abbrev step2Adic (z : Coherent2AdicInt) : Coherent2AdicInt :=
  CollatzFinitaryBridge.twoAdicStep z

/-- The coherent accelerated orbit. -/
abbrev orbit2Adic (z : Coherent2AdicInt) (k : ℕ) : Coherent2AdicInt :=
  CollatzFinitaryBridge.twoAdicOrbit z k

/-- The natural injection is injective at a sufficiently large modulus. -/
theorem natTo2Adic_injective : Function.Injective natTo2Adic :=
  CollatzFinitaryBridge.natTo2Adic_injective

/-- The coherent step restricts exactly to accelerated Collatz on naturals. -/
theorem natTo2Adic_step (n : ℕ) :
    natTo2Adic (CollatzFinitaryBridge.acceleratedStep n) =
      step2Adic (natTo2Adic n) :=
  (CollatzFinitaryBridge.twoAdicStep_natTo2Adic n).symm

/-- The coherent orbit restricts exactly to the natural accelerated orbit. -/
theorem natTo2Adic_orbit (n k : ℕ) :
    orbit2Adic (natTo2Adic n) k =
      natTo2Adic (CollatzFinitaryBridge.acceleratedOrbit n k) :=
  CollatzFinitaryBridge.twoAdicOrbit_natTo2Adic n k

/-- The closed modular formula in its additive `3^S z + C = 0` form. -/
theorem eulerLagariasResidue_formula (k : ℕ) (w : ℕ → Bool) :
    (3 : ZMod (2 ^ k)) ^ oddPrefixCount k w * eulerLagariasResidue k w +
        (cycleCorrectionPrefix k w : ZMod (2 ^ k)) = 0 := by
  have h := CollatzTwoAdicFinitary.eulerLagariasResidue_equation w k
  rw [CollatzTwoAdicFinitary.two_pow_cast_self, zero_sub] at h
  linear_combination -h

/-- Projective compatibility, including the degenerate level zero. -/
theorem proj2Adic_eulerLagariasResidue {k l : ℕ} (h : l ≤ k) (w : ℕ → Bool) :
    CollatzTwoAdicFinitary.proj2Adic h (eulerLagariasResidue k w) =
      eulerLagariasResidue l w :=
  CollatzTwoAdicFinitary.proj2Adic_eulerLagariasResidue h w

/-- A coherent state associated to a Boolean accelerated-parity stream. -/
noncomputable def parityState (s : ℕ → Bool) : Coherent2AdicInt where
  residue k := eulerLagariasResidue k s
  coherent h := CollatzTwoAdicFinitary.proj2Adic_eulerLagariasResidue h s

@[simp] theorem parityState_residue (s : ℕ → Bool) (k : ℕ) :
    (parityState s).residue k = eulerLagariasResidue k s := rfl

/-- On an actual accelerated orbit, the Euler–Lagarias state is the starting
natural number. This is the justified identification with a diagonal point. -/
theorem parityState_parityVector (n : ℕ) :
    parityState (CollatzTwoAdicFinitary.parityVector n) = natTo2Adic n := by
  apply CollatzFinitaryBridge.Coherent2AdicInt.ext
  intro k
  exact CollatzTwoAdicFinitary.eulerLagariasResidue_parityVector n k

/-- Shifting an actual accelerated parity vector agrees with one accelerated
step. It does not identify that vector with the ordinary binary expansion. -/
theorem parityVector_shift (n : ℕ) :
    (fun k => CollatzTwoAdicFinitary.parityVector n (k + 1)) =
      CollatzTwoAdicFinitary.parityVector
        (CollatzTwoAdicFinitary.acceleratedStep n) := by
  funext k
  unfold CollatzTwoAdicFinitary.parityVector
  unfold CollatzTwoAdicFinitary.acceleratedOrbit
  rw [Function.iterate_succ_apply]

/-- Euler–Lagarias states and coherent dynamics agree on actual natural
orbits after shifting the accelerated parity vector. -/
theorem parityState_shift_parityVector (n : ℕ) :
    parityState (fun k => CollatzTwoAdicFinitary.parityVector n (k + 1)) =
      step2Adic (parityState (CollatzTwoAdicFinitary.parityVector n)) := by
  calc
    _ = parityState (CollatzTwoAdicFinitary.parityVector
        (CollatzTwoAdicFinitary.acceleratedStep n)) := by rw [parityVector_shift]
    _ = natTo2Adic (CollatzTwoAdicFinitary.acceleratedStep n) :=
      parityState_parityVector _
    _ = step2Adic (natTo2Adic n) := natTo2Adic_step n
    _ = step2Adic (parityState (CollatzTwoAdicFinitary.parityVector n)) := by
      rw [parityState_parityVector]

/-- The stabilization condition for finitary natural programs. -/
def IsFinitaryProgram (z : Coherent2AdicInt) : Prop :=
  ∃ L : ℕ, ∀ k : ℕ, L ≤ k → (z.residue k).val = (z.residue L).val

/-- Positive finitary programs exclude the diagonal zero. -/
def IsPositiveFinitaryProgram (z : Coherent2AdicInt) : Prop :=
  IsFinitaryProgram z ∧ z ≠ natTo2Adic 0

/-- Stabilization is exactly membership in the natural image. The reverse
inference uses all tail levels and full downward projective coherence. -/
theorem isFinitaryProgram_iff_exists_nat (z : Coherent2AdicInt) :
    IsFinitaryProgram z ↔ ∃ n : ℕ, natTo2Adic n = z := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨(z.residue L).val, ?_⟩
    symm
    apply CollatzFinitaryBridge.eq_natTo2Adic_of_residue_tail (L := L)
    intro k hk
    apply ZMod.val_injective (2 ^ k)
    rw [ZMod.val_natCast, hL k hk]
    let : NeZero (2 ^ L) := ⟨pow_ne_zero L (by norm_num)⟩
    have hval : (z.residue L).val < 2 ^ L := ZMod.val_lt _
    have hmono : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact (Nat.mod_eq_of_lt (hval.trans_le hmono)).symm
  · rintro ⟨n, rfl⟩
    refine ⟨n + 1, fun k hk => ?_⟩
    have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    have hnL : n < 2 ^ (n + 1) := by omega
    have hmono : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hn : n < 2 ^ k := hnL.trans_le hmono
    rw [CollatzFinitaryBridge.natTo2Adic_residue,
      CollatzFinitaryBridge.natTo2Adic_residue,
      ZMod.val_natCast_of_lt hn, ZMod.val_natCast_of_lt hnL]

/-- Positive finitary programs are exactly positive diagonal naturals. -/
theorem isPositiveFinitaryProgram_iff_exists_nat (z : Coherent2AdicInt) :
    IsPositiveFinitaryProgram z ↔ ∃ n : ℕ, 0 < n ∧ natTo2Adic n = z := by
  constructor
  · rintro ⟨hfin, hne⟩
    obtain ⟨n, hn⟩ := (isFinitaryProgram_iff_exists_nat z).mp hfin
    refine ⟨n, ?_, hn⟩
    by_contra hn0
    have hz : n = 0 := by omega
    subst n
    exact hne hn.symm
  · rintro ⟨n, hn, rfl⟩
    refine ⟨(isFinitaryProgram_iff_exists_nat (natTo2Adic n)).mpr ⟨n, rfl⟩, ?_⟩
    intro hz
    have : n = 0 := natTo2Adic_injective hz
    omega

/-- Finitary-box truth on positive finitary programs. -/
def BoxFinitary (P : Coherent2AdicInt → Prop) : Prop :=
  ∀ z : Coherent2AdicInt, IsPositiveFinitaryProgram z → P z

/-- Positive pointwise truth on diagonal naturals. -/
def BoxPointwise (P : Coherent2AdicInt → Prop) : Prop :=
  ∀ n : ℕ, 0 < n → P (natTo2Adic n)

/-- The finitary/pointwise modalities are equivalent by natural-image
characterization, not by an unjustified dyadic inverse transfer. -/
theorem boxFinitary_iff_boxPointwise (P : Coherent2AdicInt → Prop) :
    BoxFinitary P ↔ BoxPointwise P := by
  exact CollatzLevel4Finitary.boxFinitary_iff_boxPointwise_of_natImage
    natTo2Adic IsPositiveFinitaryProgram isPositiveFinitaryProgram_iff_exists_nat P

/-- The `j`-th ordinary binary digit read from a coherent state. Taking the
residue itself modulo two would instead return the zeroth bit at every time. -/
def binaryBits (z : Coherent2AdicInt) (j : ℕ) : Bool :=
  (z.residue (j + 1)).val.testBit j

/-- On diagonal naturals these are exactly the ordinary base-two digits. -/
theorem binaryBits_natTo2Adic (n j : ℕ) :
    binaryBits (natTo2Adic n) j = n.testBit j := by
  simp [binaryBits, CollatzFinitaryBridge.natTo2Adic_residue,
    ZMod.val_natCast, Nat.testBit_mod_two_pow]

/-- The full coherent binary stream of a natural is its `Nat.testBit` stream. -/
theorem binaryBits_natTo2Adic_stream (n : ℕ) :
    binaryBits (natTo2Adic n) = CollatzLevel4Finitary.bitProgram n := by
  funext j
  exact binaryBits_natTo2Adic n j

/-- Cesàro frequency of the ordinary binary digits of a coherent state. -/
noncomputable def parityFrequency (z : Coherent2AdicInt) (N : ℕ) : ℝ :=
  CollatzLevel4Finitary.cesaroFrequency (binaryBits z) N

@[simp] theorem parityFrequency_natTo2Adic (n N : ℕ) :
    parityFrequency (natTo2Adic n) N =
      CollatzLevel4Finitary.cesaroFrequency (CollatzLevel4Finitary.bitProgram n) N := by
  rw [parityFrequency, binaryBits_natTo2Adic_stream]

/-- Ergodic typicality at the fair ordinary-binary frequency `1/2`. -/
def IsErgodicTypical (z : Coherent2AdicInt) : Prop :=
  Tendsto (parityFrequency z) atTop (nhds (1 / 2 : ℝ))

/-- High odd frequency in the `liminf` sense requested by the brief. -/
def HighOddFrequency (z : Coherent2AdicInt) : Prop :=
  Real.log 2 / Real.log 3 ≤ liminf (parityFrequency z) Filter.atTop

/-- Finitary natural programs have binary frequency tending to zero. -/
theorem tendsto_parityFrequency_of_finitary {z : Coherent2AdicInt}
    (hz : IsFinitaryProgram z) : Tendsto (parityFrequency z) atTop (nhds 0) := by
  obtain ⟨n, rfl⟩ := (isFinitaryProgram_iff_exists_nat z).mp hz
  rw [show parityFrequency (natTo2Adic n) =
    CollatzLevel4Finitary.cesaroFrequency (CollatzLevel4Finitary.bitProgram n) from
      funext (parityFrequency_natTo2Adic n)]
  exact CollatzLevel4Finitary.tendsto_cesaroFrequency_of_finitary
    (CollatzLevel4Finitary.isFinitaryProgram_bitProgram n)

/-- Finitary natural programs are not fair-frequency ergodic typical. -/
theorem not_isErgodicTypical_of_finitary {z : Coherent2AdicInt}
    (hz : IsFinitaryProgram z) : ¬ IsErgodicTypical z := by
  intro htyp
  have hzero := tendsto_parityFrequency_of_finitary hz
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique htyp hzero
  norm_num at heq

/-- The `liminf` binary frequency of every finitary natural program is zero. -/
theorem liminf_parityFrequency_of_finitary {z : Coherent2AdicInt}
    (hz : IsFinitaryProgram z) : liminf (parityFrequency z) atTop = 0 :=
  (tendsto_parityFrequency_of_finitary hz).liminf_eq

/-- The logarithmic critical threshold is strictly positive. -/
theorem thetaCrit_pos : 0 < Real.log 2 / Real.log 3 := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- The high-tail part of the strong carry hypothesis is automatic on
finitary programs; the separate cycle exclusion is the substantive input. -/
theorem not_highOddFrequency_of_finitary {z : Coherent2AdicInt}
    (hz : IsFinitaryProgram z) : ¬ HighOddFrequency z := by
  rw [HighOddFrequency, liminf_parityFrequency_of_finitary hz]
  exact not_le_of_gt thetaCrit_pos

/-- A positive-period coherent point outside the trivial natural two-cycle. -/
def NontrivialPeriodic (z : Coherent2AdicInt) : Prop :=
  ∃ k : ℕ, 0 < k ∧ orbit2Adic z k = z ∧
    z ≠ natTo2Adic 1 ∧ z ≠ natTo2Adic 2

/-- Zero is a positive-period coherent point outside the two natural cycle
points. This shows why the strong carry hypothesis must exclude zero from
its domain rather than range over all finitary programs. -/
theorem nontrivialPeriodic_zero : NontrivialPeriodic (natTo2Adic 0) := by
  refine ⟨1, by omega, ?_, ?_, ?_⟩
  · change CollatzFinitaryBridge.twoAdicOrbit
      (CollatzFinitaryBridge.natTo2Adic 0) 1 = CollatzFinitaryBridge.natTo2Adic 0
    rw [CollatzFinitaryBridge.twoAdicOrbit_natTo2Adic]
    congr 1
  · intro h
    have : (0 : ℕ) = 1 := natTo2Adic_injective h
    omega
  · intro h
    have : (0 : ℕ) = 2 := natTo2Adic_injective h
    omega

/-- [H] New finitary carry-cancellation obstruction on positive programs.
It excludes both the `liminf` high-frequency tail and nontrivial coherent
cycles. Quantifying over zero as well would make it false. On positive finitary
natural programs the high-frequency conjunct is automatic, so this interface
is equivalent to `FinitaryCycleExclusion`, not to global convergence. In the
conditional closure below, rigidity plus Lyapunov descent already suffice;
under rigidity, Lyapunov descent is itself equivalent to the global conclusion
by well-founded descent. The present route through `hF` and cycle exclusion is
therefore not an independently weaker convergence hypothesis. -/
def FinitaryCarryObstruction : Prop :=
  ∀ z : Coherent2AdicInt, IsPositiveFinitaryProgram z →
    ¬ HighOddFrequency z ∧ ¬ NontrivialPeriodic z

/-- The non-vacuous part of the strong carry hypothesis, on positive programs. -/
def FinitaryCycleExclusion : Prop :=
  ∀ z : Coherent2AdicInt, IsPositiveFinitaryProgram z → ¬ NontrivialPeriodic z

/-- On positive finitary natural programs the strong carry obstruction is
equivalent to cycle exclusion, because its frequency conjunct is proved above. -/
theorem finitaryCarryObstruction_iff_cycleExclusion :
    FinitaryCarryObstruction ↔ FinitaryCycleExclusion := by
  constructor
  · intro h z hz
    exact (h z hz).2
  · intro h z hz
    exact ⟨not_highOddFrequency_of_finitary hz.1, h z hz⟩

/-- The coefficient `2^k - 3^S` of a finite periodic word. -/
abbrev periodicLambda (k S : ℕ) : ℤ := CollatzFinitaryBridge.periodicLambda k S

/-- Number of odd entries of a finite word. -/
abbrev periodicOddCount (k : ℕ) (w : Fin k → Bool) : ℕ :=
  CollatzFinitaryBridge.wordOdds k w

/-- Integer correction of a finite word. -/
abbrev periodicCorrection (k : ℕ) (w : Fin k → Bool) : ℤ :=
  CollatzFinitaryBridge.wordCorrection k w

/-- The canonical periodic residue `Λ⁻¹ C`. -/
noncomputable abbrev periodicResidue {k : ℕ} (hk : 0 < k) (S : ℕ) (C : ℤ) (L : ℕ) :
    ZMod (2 ^ L) := CollatzFinitaryBridge.periodicResidue hk S C L

/-- The coherent state attached directly to a prescribed finite parity word.
It is not identified with `parityState` of an arbitrary infinite stream. -/
noncomputable def periodicState {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) :
    Coherent2AdicInt where
  residue := CollatzFinitaryBridge.wordResidue hk w
  coherent h := CollatzFinitaryBridge.isDyadicCoherent_wordResidue hk w h

@[simp] theorem periodicState_residue {k : ℕ} (hk : 0 < k)
    (w : Fin k → Bool) (L : ℕ) :
    (periodicState hk w).residue L = CollatzFinitaryBridge.wordResidue hk w L := rfl

/-- The periodic coherent state satisfies `Λ z = C` at every finite level. -/
theorem lambda_mul_periodicState_residue {k : ℕ} (hk : 0 < k)
    (w : Fin k → Bool) (L : ℕ) :
    (periodicLambda k (periodicOddCount k w) : ZMod (2 ^ L)) *
        (periodicState hk w).residue L = (periodicCorrection k w : ZMod (2 ^ L)) :=
  CollatzFinitaryBridge.lambda_mul_wordResidue hk w L

/-- Integer scalar multiplication on a coherent state. -/
def zmodSMul (q : ℤ) (z : Coherent2AdicInt) : Coherent2AdicInt where
  residue L := (q : ZMod (2 ^ L)) * z.residue L
  coherent h := by
    simp only [ZMod.castHom_apply, map_mul, z.coherent h,
      ZMod.cast_intCast (pow_dvd_pow 2 h)]

/-- The global coherent form of the periodic cycle equation. -/
theorem periodic_cycle_equation {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) :
    zmodSMul (periodicLambda k (periodicOddCount k w)) (periodicState hk w) =
      intTo2Adic (periodicCorrection k w) := by
  apply CollatzFinitaryBridge.Coherent2AdicInt.ext
  intro L
  exact lambda_mul_periodicState_residue hk w L

/-- Equality of a periodic coherent state with a diagonal natural point is
exactly the all-level integer-cast condition. -/
theorem periodicState_eq_natTo2Adic_iff {k : ℕ} (hk : 0 < k)
    (w : Fin k → Bool) (n : ℕ) :
    periodicState hk w = natTo2Adic n ↔
      ∀ L : ℕ, ((n : ℤ) : ZMod (2 ^ L)) = CollatzFinitaryBridge.wordResidue hk w L := by
  constructor
  · intro h L
    have hres := congrArg (fun z : Coherent2AdicInt => z.residue L) h
    simpa using hres.symm
  · intro h
    apply CollatzFinitaryBridge.Coherent2AdicInt.ext
    intro L
    simpa using (h L).symm

/-- Any integer affine fixed point has the canonical periodic residues. -/
theorem int_cast_wordResidue_of_affine_fixed {k : ℕ} {w : Fin k → Bool} {z : ℤ}
    (hk : 0 < k) (hz : CollatzFinitaryBridge.affineRun k w (z : ℚ) = (z : ℚ)) (L : ℕ) :
    (z : ZMod (2 ^ L)) = CollatzFinitaryBridge.wordResidue hk w L := by
  have hcycle := CollatzFinitaryBridge.cycle_equation_of_affine_fixed hz
  apply (CollatzFinitaryBridge.isUnit_periodicLambda_zmod hk
    (periodicOddCount k w) L).mul_left_cancel
  calc
    (periodicLambda k (periodicOddCount k w) : ZMod (2 ^ L)) * (z : ZMod (2 ^ L)) =
        (periodicCorrection k w : ZMod (2 ^ L)) := by
      rw [← Int.cast_mul, hcycle]
    _ = (periodicLambda k (periodicOddCount k w) : ZMod (2 ^ L)) *
        CollatzFinitaryBridge.wordResidue hk w L :=
      (CollatzFinitaryBridge.lambda_mul_wordResidue hk w L).symm

/-- Conversely, one fixed integer with all canonical residues satisfies the
integer cycle equation: every power of two divides their difference. -/
theorem affine_fixed_of_int_cast_wordResidue {k : ℕ} {w : Fin k → Bool} {z : ℤ}
    (hk : 0 < k)
    (hz : ∀ L : ℕ, (z : ZMod (2 ^ L)) = CollatzFinitaryBridge.wordResidue hk w L) :
    CollatzFinitaryBridge.affineRun k w (z : ℚ) = (z : ℚ) := by
  apply CollatzFinitaryBridge.affine_fixed_of_cycle_equation
  have hdvd : ∀ L : ℕ, 2 ^ L ∣
      (periodicCorrection k w - periodicLambda k (periodicOddCount k w) * z).natAbs := by
    intro L
    have hcast : ((periodicLambda k (periodicOddCount k w) * z : ℤ) : ZMod (2 ^ L)) =
        (periodicCorrection k w : ZMod (2 ^ L)) := by
      rw [Int.cast_mul, hz, CollatzFinitaryBridge.lambda_mul_wordResidue]
    have hdivZ : ((2 ^ L : ℕ) : ℤ) ∣
        periodicCorrection k w - periodicLambda k (periodicOddCount k w) * z :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub
        (periodicLambda k (periodicOddCount k w) * z)
        (periodicCorrection k w) (2 ^ L)).mp hcast
    exact Int.natCast_dvd.mp hdivZ
  have hzero : periodicCorrection k w - periodicLambda k (periodicOddCount k w) * z = 0 := by
    by_contra hn
    have hpos : 0 < (periodicCorrection k w -
        periodicLambda k (periodicOddCount k w) * z).natAbs := Int.natAbs_pos.mpr hn
    have hle := Nat.le_of_dvd hpos
      (hdvd (periodicCorrection k w - periodicLambda k (periodicOddCount k w) * z).natAbs)
    exact (Nat.not_le_of_lt Nat.lt_two_pow_self) hle
  exact (sub_eq_zero.mp hzero).symm

/-- Pointwise affine-fixed/all-level-residue equivalence for the same integer. -/
theorem int_affine_fixed_iff_int_cast_wordResidue {k : ℕ} (hk : 0 < k)
    (w : Fin k → Bool) (z : ℤ) :
    CollatzFinitaryBridge.affineRun k w (z : ℚ) = (z : ℚ) ↔
      ∀ L : ℕ, (z : ZMod (2 ^ L)) = CollatzFinitaryBridge.wordResidue hk w L :=
  ⟨int_cast_wordResidue_of_affine_fixed hk, affine_fixed_of_int_cast_wordResidue hk⟩

/-- Natural-image membership of the periodic state is equivalent to a
nonnegative integer affine fixed point. -/
theorem exists_nat_periodicState_iff_exists_nonneg_int_affine_fixed
    {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) :
    (∃ n : ℕ, periodicState hk w = natTo2Adic n) ↔
      ∃ z : ℤ, 0 ≤ z ∧ CollatzFinitaryBridge.affineRun k w (z : ℚ) = (z : ℚ) := by
  constructor
  · rintro ⟨n, hn⟩
    have hcasts := (periodicState_eq_natTo2Adic_iff hk w n).mp hn
    have hfixed : CollatzFinitaryBridge.affineRun k w ((n : ℤ) : ℚ) = ((n : ℤ) : ℚ) :=
      affine_fixed_of_int_cast_wordResidue hk hcasts
    exact ⟨(n : ℤ), by exact_mod_cast Nat.zero_le n, hfixed⟩
  · rintro ⟨z, hz, hfixed⟩
    refine ⟨z.toNat, (periodicState_eq_natTo2Adic_iff hk w z.toNat).mpr ?_⟩
    intro L
    rw [Int.toNat_of_nonneg hz]
    exact int_cast_wordResidue_of_affine_fixed hk hfixed L

/-- Under explicit `0 < Λ` and `0 < S`, positive natural-image membership is
exactly divisibility of the correction by `Λ`. -/
theorem exists_pos_nat_periodicState_iff_lambda_dvd
    {k : ℕ} (hk : 0 < k) (w : Fin k → Bool)
    (hΛ : 0 < periodicLambda k (periodicOddCount k w)) (hS : 0 < periodicOddCount k w) :
    (∃ n : ℕ, 0 < n ∧ periodicState hk w = natTo2Adic n) ↔
      periodicLambda k (periodicOddCount k w) ∣ periodicCorrection k w := by
  constructor
  · rintro ⟨n, hn, hstate⟩
    have hcasts := (periodicState_eq_natTo2Adic_iff hk w n).mp hstate
    have hfixed : CollatzFinitaryBridge.affineRun k w ((n : ℤ) : ℚ) = ((n : ℤ) : ℚ) :=
      affine_fixed_of_int_cast_wordResidue hk hcasts
    apply (CollatzFinitaryBridge.exists_pos_int_affine_fixed_iff_lambda_dvd_correction
      hk w hΛ hS).mp
    exact ⟨(n : ℤ), by exact_mod_cast hn, hfixed⟩
  · intro hdvd
    obtain ⟨z, hz, hfixed⟩ :=
      (CollatzFinitaryBridge.exists_pos_int_affine_fixed_iff_lambda_dvd_correction
        hk w hΛ hS).mpr hdvd
    have hnatpos : 0 < z.toNat := by
      have hcast : (0 : ℤ) < (z.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hz.le]
        exact hz
      exact_mod_cast hcast
    refine ⟨z.toNat, hnatpos,
      (periodicState_eq_natTo2Adic_iff hk w z.toNat).mpr ?_⟩
    intro L
    rw [Int.toNat_of_nonneg hz.le]
    exact int_cast_wordResidue_of_affine_fixed hk hfixed L

/-- Positive natural-image membership of the periodic state is equivalent to
an actual positive accelerated Collatz cycle with the same parity word. -/
theorem exists_pos_nat_periodicState_iff_exists_pos_nat_cycle_with_parity
    {k : ℕ} (hk : 0 < k) (w : Fin k → Bool)
    (hΛ : 0 < periodicLambda k (periodicOddCount k w)) (hS : 0 < periodicOddCount k w) :
    (∃ n : ℕ, 0 < n ∧ periodicState hk w = natTo2Adic n) ↔
      ∃ n : ℕ, 0 < n ∧ CollatzFinitaryBridge.natAcceleratedOrbit n k = n ∧
        CollatzFinitaryBridge.IsActualParityWord k w (n : ℤ) :=
  (exists_pos_nat_periodicState_iff_lambda_dvd hk w hΛ hS).trans
    (CollatzFinitaryBridge.exists_pos_nat_cycle_with_parity_iff_lambda_dvd_correction
      hk w hΛ hS).symm

/-- The natural accelerated maps used by the periodic and closure components
are definitionally the same. -/
theorem natAcceleratedStep_eq_closure (n : ℕ) :
    CollatzFinitaryBridge.natAcceleratedStep n =
      CollatzLevel4Closure.acceleratedStep n := rfl

/-- Their natural accelerated orbits agree as well. -/
theorem natAcceleratedOrbit_eq_closure (n k : ℕ) :
    CollatzFinitaryBridge.natAcceleratedOrbit n k =
      CollatzLevel4Closure.acceleratedOrbit n k := rfl

/-- [C] Full conditional closure, keeping the older `limsup` rigidity separate
from the new `liminf` carry obstruction. The displayed proof uses `hF` to
obtain cycle exclusion and then boundedness. Logically, however, `hR` and `hD`
already give positive-time strict descent and hence global convergence by
well-founded induction; under `hR`, `hD` is equivalent to that conclusion. -/
theorem collatz_global_convergence_of_finitary_rigidity
    (hF : FinitaryCarryObstruction)
    (hR : CollatzLevel4Closure.DiophantineFinitePrefixRigidity)
    (hD : CollatzLevel4Closure.LyapunovDescentHypothesis) :
    ∀ n : ℕ, 0 < n → CollatzLevel4Closure.ReachesOne
      CollatzLevel4Closure.acceleratedStep n := by
  have hcycles : CollatzLevel4Closure.OnlyTrivialPositiveCycles
      CollatzLevel4Closure.acceleratedStep := by
    intro x hx
    by_cases hx2 : x ≤ 2
    · have hxpos := hx.1
      omega
    · exfalso
      let z := natTo2Adic x
      have hfin : IsPositiveFinitaryProgram z :=
        (isPositiveFinitaryProgram_iff_exists_nat z).mpr ⟨x, hx.1, rfl⟩
      have hno : ¬ NontrivialPeriodic z := (hF z hfin).2
      apply hno
      obtain ⟨p, hp, hper⟩ := hx.2
      refine ⟨p, hp, ?_, ?_, ?_⟩
      · change CollatzFinitaryBridge.twoAdicOrbit
          (CollatzFinitaryBridge.natTo2Adic x) p = CollatzFinitaryBridge.natTo2Adic x
        rw [CollatzFinitaryBridge.twoAdicOrbit_natTo2Adic]
        exact congrArg CollatzFinitaryBridge.natTo2Adic hper
      · intro heq
        have hx1 : x = 1 := natTo2Adic_injective heq
        omega
      · intro heq
        have hx2' : x = 2 := natTo2Adic_injective heq
        omega
  exact CollatzLevel4Closure.reachesOne_of_rigidity_and_lyapunov_and_cycles hR hD hcycles

/-- [C] Modal form of conditional convergence. -/
theorem boxFinitary_reachesOne_of_finitary_rigidity
    (hF : FinitaryCarryObstruction)
    (hR : CollatzLevel4Closure.DiophantineFinitePrefixRigidity)
    (hD : CollatzLevel4Closure.LyapunovDescentHypothesis) :
    BoxFinitary (fun z => ∃ n : ℕ, 0 < n ∧ natTo2Adic n = z ∧
      CollatzLevel4Closure.ReachesOne CollatzLevel4Closure.acceleratedStep n) := by
  intro z hz
  obtain ⟨n, hn, rfl⟩ := (isPositiveFinitaryProgram_iff_exists_nat z).mp hz
  exact ⟨n, hn, rfl, collatz_global_convergence_of_finitary_rigidity hF hR hD n hn⟩


end Collatz2AdicFinitaryBridge
