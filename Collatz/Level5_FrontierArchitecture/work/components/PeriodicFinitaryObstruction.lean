import Mathlib

set_option warningAsError true

/-!
# Periodic finitary obstruction: exact stabilization and rank boundaries

This autonomous Level 5 component does not assert any open Collatz statement.
It isolates three elementary points used by the periodic finitary bridge.

* For the canonical residue stream of `n`, stabilization from a *specified*
  level `L` is exactly the height bound `n < 2^L`.  Every natural image is
  finitary, with the explicit (deliberately non-minimal) rank `L = n`.
* A positive natural fixed point of the closed affine periodic map is
  characterized by divisibility, with coefficient and correction positivity
  kept explicit.  Rational affine fixed points can be spurious.
* Divisibility data with arbitrary correction `C` cannot have a stabilization
  rank depending only on `(k,S)`.  A height bound is exactly what supplies
  such a rank.  For a fixed finite family of words, a separate finite-sup
  argument gives a uniform but not intrinsically effective rank; the no-go
  theorem below is therefore explicitly about arbitrary correction data, not
  about the finitely many actual word corrections of fixed length.

Only `Mathlib` is imported.  No Level 1--4 source is modified or assumed.
-/

namespace CollatzLevel5Periodic

open Function

/-- The values of the canonical diagonal residues of `n`.  This is the
`ZMod.val` stream of the Level 4 natural image, written using only naturals. -/
def natResidue (n k : ℕ) : ℕ := n % 2 ^ k

/-- A residue-value stream is constant from level `L` onwards. -/
def StableFrom (r : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ k : ℕ, L ≤ k → r k = r L

/-- The usual tail-stabilization (finitary) predicate. -/
def FinitaryStream (r : ℕ → ℕ) : Prop := ∃ L : ℕ, StableFrom r L

lemma natResidue_eq_self_of_lt {n k : ℕ} (h : n < 2 ^ k) :
    natResidue n k = n := Nat.mod_eq_of_lt h

/-- Stabilization of a canonical natural image at a prescribed level is
exactly a strict power-of-two height bound.  In particular, at `L = 0` both
sides are equivalent to `n = 0`. -/
theorem stableFrom_natResidue_iff (n L : ℕ) :
    StableFrom (natResidue n) L ↔ n < 2 ^ L := by
  constructor
  · intro h
    let K := max L n
    have hLK : L ≤ K := le_max_left _ _
    have hnK : n < 2 ^ K := by
      have hn : n < 2 ^ n := Nat.lt_two_pow_self
      exact hn.trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have heq := h K hLK
    change n % 2 ^ K = n % 2 ^ L at heq
    rw [Nat.mod_eq_of_lt hnK] at heq
    apply (Nat.mod_eq_iff_lt (pow_ne_zero L (by norm_num : 2 ≠ 0))).mp
    exact heq.symm
  · intro hn k hLk
    have hpow : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hLk
    have hnL : natResidue n L = n := natResidue_eq_self_of_lt hn
    have hnk : natResidue n k = n := natResidue_eq_self_of_lt (hn.trans_le hpow)
    rw [hnk, hnL]

/-- A larger level remains a valid stabilization rank. -/
theorem StableFrom.mono {r : ℕ → ℕ} {L M : ℕ}
    (h : StableFrom r L) (hLM : L ≤ M) : StableFrom r M := by
  intro k hMk
  exact (h k (hLM.trans hMk)).trans (h M hLM).symm

/-- Every canonical natural image is finitary.  No periodicity, positivity,
or dynamical hypothesis is needed; `L = n` works by `Nat.lt_two_pow_self`. -/
theorem finitaryStream_natResidue (n : ℕ) : FinitaryStream (natResidue n) :=
  ⟨n, (stableFrom_natResidue_iff n n).mpr Nat.lt_two_pow_self⟩

/-- At level zero, stabilization holds exactly for the zero natural image. -/
theorem stableFrom_natResidue_zero_iff (n : ℕ) :
    StableFrom (natResidue n) 0 ↔ n = 0 := by
  rw [stableFrom_natResidue_iff]
  omega

/-- Concrete boundary checks at levels zero, one, and two. -/
theorem stabilization_boundary_tests :
    StableFrom (natResidue 0) 0 ∧
      ¬ StableFrom (natResidue 1) 0 ∧
      StableFrom (natResidue 1) 1 ∧
      ¬ StableFrom (natResidue 2) 1 ∧
      StableFrom (natResidue 2) 2 := by
  norm_num [stableFrom_natResidue_iff]

/-- Existence of a stabilization rank needs no effective arithmetic input:
for a natural image it is equivalent to some strict power-of-two height bound. -/
theorem finitaryStream_natResidue_iff (n : ℕ) :
    FinitaryStream (natResidue n) ↔ ∃ L : ℕ, n < 2 ^ L := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, (stableFrom_natResidue_iff n L).mp hL⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, (stableFrom_natResidue_iff n L).mpr hL⟩

/-- A positive point with a positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ p : ℕ, 0 < p ∧ T^[p] n = n

/-- The nontrivial positive cycles excluded by the frontier interface. -/
def NontrivialPositivePeriodic (T : ℕ → ℕ) (n : ℕ) : Prop :=
  PositivePeriodicPoint T n ∧ n ≠ 1 ∧ n ≠ 2

/-- Every positive periodic point is one of the two trivial-cycle points. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, PositivePeriodicPoint T n → n = 1 ∨ n = 2

/-- Cycle exclusion phrased on positive, finitary natural images.  The
stabilization premise is intentionally visible in the statement. -/
def FinitaryNaturalCycleExclusion (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → FinitaryStream (natResidue n) →
    ¬ NontrivialPositivePeriodic T n

/-- The finitary-natural formulation is exactly ordinary positive cycle
exclusion.  The reverse direction uses automatic finitarity of every natural
image; it does not derive finitarity from periodicity or from affine data. -/
theorem finitaryNaturalCycleExclusion_iff_onlyTrivialPositiveCycles (T : ℕ → ℕ) :
    FinitaryNaturalCycleExclusion T ↔ OnlyTrivialPositiveCycles T := by
  constructor
  · intro h n hn
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    by_cases hn2 : n = 2
    · exact Or.inr hn2
    exfalso
    exact h n hn.1 (finitaryStream_natResidue n) ⟨hn, hn1, hn2⟩
  · intro h n hn _hfin hnontriv
    rcases h n hnontriv.1 with hn1 | hn2
    · exact hnontriv.2.1 hn1
    · exact hnontriv.2.2 hn2

/-- Periodicity is not what makes a natural image finitary: the conclusion
already holds for every natural, periodic or not. -/
theorem finitaryStream_of_positivePeriodicPoint {T : ℕ → ℕ} {n : ℕ}
    (_hn : PositivePeriodicPoint T n) : FinitaryStream (natResidue n) :=
  finitaryStream_natResidue n

/-- A finite family of individually stabilized streams has one uniform rank.
This finite-sup fact must not be confused with an effective formula for a
family parameterized by unbounded natural heights. -/
theorem exists_uniform_stableFrom_of_fintype {ι : Type*} [Fintype ι]
    (r : ι → ℕ → ℕ) (rank : ι → ℕ)
    (h : ∀ i, StableFrom (r i) (rank i)) :
    ∃ B : ℕ, ∀ i, StableFrom (r i) B := by
  classical
  refine ⟨Finset.univ.sup rank, fun i => ?_⟩
  exact (h i).mono (Finset.le_sup (Finset.mem_univ i))

/-- The accelerated Collatz map, used only for the zero-period boundary test. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- A periodic point outside the two trivial values, without a positivity
assumption.  Zero belongs here and shows why the strong exclusion is restricted
to positive programs. -/
def NontrivialPeriodicPoint (T : ℕ → ℕ) (n : ℕ) : Prop :=
  (∃ p : ℕ, 0 < p ∧ T^[p] n = n) ∧ n ≠ 1 ∧ n ≠ 2

/-- Zero is a positive-period accelerated point outside `1` and `2`. -/
theorem zero_nontrivialPeriodicPoint : NontrivialPeriodicPoint acceleratedStep 0 := by
  refine ⟨⟨1, by omega, ?_⟩, by norm_num, by norm_num⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The positive-cycle interface is nonvacuous at the odd trivial-cycle point. -/
theorem accelerated_one_positivePeriodicPoint :
    PositivePeriodicPoint acceleratedStep 1 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The other representative of the trivial accelerated two-cycle. -/
theorem accelerated_two_positivePeriodicPoint :
    PositivePeriodicPoint acceleratedStep 2 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Actual natural periodic points are finitary with the explicit witness `n`.
The two conjuncts are independent proofs; the second does not use the first. -/
theorem accelerated_trivial_cycles_are_finitary :
    (PositivePeriodicPoint acceleratedStep 1 ∧ FinitaryStream (natResidue 1)) ∧
      (PositivePeriodicPoint acceleratedStep 2 ∧ FinitaryStream (natResidue 2)) := by
  exact ⟨⟨accelerated_one_positivePeriodicPoint, finitaryStream_natResidue 1⟩,
    accelerated_two_positivePeriodicPoint, finitaryStream_natResidue 2⟩

/-- The cycle coefficient `Λ = 2^k - 3^S`. -/
def periodicLambda (k S : ℕ) : ℤ := 2 ^ k - 3 ^ S

/-- The closed affine map associated to period `k`, odd count `S`, and integer
correction `C`.  For an actual finite word this is its Böhm--Sontacchi affine
run; here `C` is deliberately arbitrary unless separately restricted. -/
noncomputable def periodicAffineMap (k S : ℕ) (C : ℤ) (q : ℚ) : ℚ :=
  ((3 : ℚ) ^ S * q + (C : ℚ)) / (2 : ℚ) ^ k

/-- A rational fixed point is exactly a solution of the cycle equation.
This includes degenerate data; no parity realization is hidden in the claim. -/
theorem periodicAffineMap_fixed_iff_cycleEquation (k S : ℕ) (C : ℤ) (q : ℚ) :
    periodicAffineMap k S C q = q ↔
      (periodicLambda k S : ℚ) * q = (C : ℚ) := by
  have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold periodicAffineMap
  constructor
  · intro h
    have hmul := (div_eq_iff h2).mp h
    unfold periodicLambda
    push_cast
    linear_combination -hmul
  · intro h
    apply (div_eq_iff h2).mpr
    unfold periodicLambda at h
    push_cast at h
    linear_combination -h

/-- Positive natural solutions of the integer cycle equation. -/
def PositiveNaturalCycleEquation (k S : ℕ) (C : ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ periodicLambda k S * (n : ℤ) = C

/-- Positive natural fixed points of the closed affine map. -/
def PositiveNaturalAffineFixed (k S : ℕ) (C : ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ periodicAffineMap k S C (n : ℚ) = (n : ℚ)

/-- Affine fixed-point and cycle-equivalent formulations are identical on
positive naturals. -/
theorem positiveNaturalAffineFixed_iff_cycleEquation (k S : ℕ) (C : ℤ) :
    PositiveNaturalAffineFixed k S C ↔ PositiveNaturalCycleEquation k S C := by
  constructor
  · rintro ⟨n, hn, hfixed⟩
    refine ⟨n, hn, ?_⟩
    have hQ := (periodicAffineMap_fixed_iff_cycleEquation k S C (n : ℚ)).mp hfixed
    exact_mod_cast hQ
  · rintro ⟨n, hn, heq⟩
    refine ⟨n, hn, (periodicAffineMap_fixed_iff_cycleEquation k S C (n : ℚ)).mpr ?_⟩
    exact_mod_cast heq

/-- Under `0 < Λ`, positive natural solutions are exactly divisibility plus a
positive correction.  The correction conjunct is essential for arbitrary `C`;
for an actual word it follows from the separate positive-odd-count input. -/
theorem positiveNaturalCycleEquation_iff_lambda_dvd_and_correction_pos
    (k S : ℕ) (C : ℤ) (hΛ : 0 < periodicLambda k S) :
    PositiveNaturalCycleEquation k S C ↔ periodicLambda k S ∣ C ∧ 0 < C := by
  constructor
  · rintro ⟨n, hn, heq⟩
    refine ⟨⟨n, heq.symm⟩, ?_⟩
    rw [← heq]
    exact mul_pos hΛ (by exact_mod_cast hn)
  · rintro ⟨⟨q, hCq⟩, hC⟩
    have hq : 0 < q := by
      by_contra hq
      have hnonpos : q ≤ 0 := le_of_not_gt hq
      have hprod : periodicLambda k S * q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hΛ.le hnonpos
      rw [← hCq] at hprod
      exact (not_le_of_gt hC) hprod
    refine ⟨q.toNat, ?_, ?_⟩
    · have hcast : (0 : ℤ) < (q.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hq.le]
        exact hq
      exact_mod_cast hcast
    · rw [Int.toNat_of_nonneg hq.le]
      exact hCq.symm

/-- Explicit positive periodic data.  Positivity of the period and odd count
is retained even though the generic divisibility proof directly uses the
coefficient and correction fields. -/
structure PositivePeriodicData (k S : ℕ) (C : ℤ) : Prop where
  period_pos : 0 < k
  odds_pos : 0 < S
  lambda_pos : 0 < periodicLambda k S
  correction_pos : 0 < C

/-- With all positivity fields exposed, positive natural affine membership is
exactly `Λ ∣ C`.  This is arithmetic membership, not by itself a claim about
an actual accelerated orbit with a prescribed parity word. -/
theorem positiveNaturalAffineFixed_iff_lambda_dvd
    (k S : ℕ) (C : ℤ) (h : PositivePeriodicData k S C) :
    PositiveNaturalAffineFixed k S C ↔ periodicLambda k S ∣ C := by
  rw [positiveNaturalAffineFixed_iff_cycleEquation,
    positiveNaturalCycleEquation_iff_lambda_dvd_and_correction_pos k S C h.lambda_pos]
  exact and_iff_left h.correction_pos

/-- A positive rational affine fixed point need not be a natural fixed point:
`k = 3`, `S = 1`, `C = 1` has `Λ = 5` and rational state `1/5`. -/
theorem positive_rational_affine_fixed_can_be_spurious :
    0 < periodicLambda 3 1 ∧
      periodicAffineMap 3 1 1 (1 / 5 : ℚ) = (1 / 5 : ℚ) ∧
      ¬ PositiveNaturalAffineFixed 3 1 1 := by
  refine ⟨by norm_num [periodicLambda], by norm_num [periodicAffineMap], ?_⟩
  rw [positiveNaturalAffineFixed_iff_cycleEquation]
  rintro ⟨n, hn, heq⟩
  norm_num [periodicLambda] at heq
  omega

/-- Positive odd count and positive correction do not replace `0 < Λ`.
The all-odd length-two data has `Λ = -5`, integer affine state `-1`, and no
positive natural state. -/
theorem negative_lambda_affine_fixed_is_not_positive :
    0 < (2 : ℕ) ∧
      periodicAffineMap 2 2 5 (-1 : ℚ) = (-1 : ℚ) ∧
      ¬ PositiveNaturalAffineFixed 2 2 5 := by
  refine ⟨by norm_num, by norm_num [periodicAffineMap], ?_⟩
  rw [positiveNaturalAffineFixed_iff_cycleEquation]
  rintro ⟨n, hn, heq⟩
  norm_num [periodicLambda] at heq
  omega

/-- Cycle-equation data with positive period, odd count, coefficient and
natural state.  The correction is intentionally unrestricted apart from the
equation, so this is not the finite set of actual word corrections. -/
def PositiveCycleEquationData (k S : ℕ) (C : ℤ) (n : ℕ) : Prop :=
  0 < k ∧ 0 < S ∧ 0 < n ∧ 0 < periodicLambda k S ∧
    periodicLambda k S * (n : ℤ) = C

/-- A purported rank depending only on `k` and `S` for arbitrary correction
data. -/
def HeightFreeRank (rank : ℕ → ℕ → ℕ) : Prop :=
  ∀ k S C n, PositiveCycleEquationData k S C n →
    StableFrom (natResidue n) (rank k S)

/-- No height-free rank exists for arbitrary correction data, even with
`0 < k`, `0 < S`, `0 < Λ`, and positive natural affine membership.  At fixed
`(k,S) = (3,1)`, take `n = 2^(rank 3 1)` and `C = Λ*n`. -/
theorem no_heightFreeRank : ¬ ∃ rank : ℕ → ℕ → ℕ, HeightFreeRank rank := by
  rintro ⟨rank, hrank⟩
  let L := rank 3 1
  let n := 2 ^ L
  let C : ℤ := periodicLambda 3 1 * (n : ℤ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hdata : PositiveCycleEquationData 3 1 C n := by
    refine ⟨by norm_num, by norm_num, hn, by norm_num [periodicLambda], ?_⟩
    rfl
  have hstable := hrank 3 1 C n hdata
  have hlt := (stableFrom_natResidue_iff n (rank 3 1)).mp hstable
  change n < 2 ^ L at hlt
  rw [show n = 2 ^ L from rfl] at hlt
  exact (lt_irrefl _ hlt)

/-- Once a height bound is supplied, the same level is an exact stabilization
rank for every such cycle-equation datum. -/
theorem stableFrom_of_height_bound {k S : ℕ} {C : ℤ} {n L : ℕ}
    (_hdata : PositiveCycleEquationData k S C n) (hheight : n < 2 ^ L) :
    StableFrom (natResidue n) L :=
  (stableFrom_natResidue_iff n L).mpr hheight

end CollatzLevel5Periodic

#print axioms CollatzLevel5Periodic.stableFrom_natResidue_iff
#print axioms CollatzLevel5Periodic.StableFrom.mono
#print axioms CollatzLevel5Periodic.finitaryStream_natResidue
#print axioms CollatzLevel5Periodic.stableFrom_natResidue_zero_iff
#print axioms CollatzLevel5Periodic.stabilization_boundary_tests
#print axioms CollatzLevel5Periodic.finitaryStream_natResidue_iff
#print axioms CollatzLevel5Periodic.finitaryNaturalCycleExclusion_iff_onlyTrivialPositiveCycles
#print axioms CollatzLevel5Periodic.finitaryStream_of_positivePeriodicPoint
#print axioms CollatzLevel5Periodic.exists_uniform_stableFrom_of_fintype
#print axioms CollatzLevel5Periodic.zero_nontrivialPeriodicPoint
#print axioms CollatzLevel5Periodic.accelerated_one_positivePeriodicPoint
#print axioms CollatzLevel5Periodic.accelerated_two_positivePeriodicPoint
#print axioms CollatzLevel5Periodic.accelerated_trivial_cycles_are_finitary
#print axioms CollatzLevel5Periodic.periodicAffineMap_fixed_iff_cycleEquation
#print axioms CollatzLevel5Periodic.positiveNaturalAffineFixed_iff_cycleEquation
#print axioms CollatzLevel5Periodic.positiveNaturalCycleEquation_iff_lambda_dvd_and_correction_pos
#print axioms CollatzLevel5Periodic.positiveNaturalAffineFixed_iff_lambda_dvd
#print axioms CollatzLevel5Periodic.positive_rational_affine_fixed_can_be_spurious
#print axioms CollatzLevel5Periodic.negative_lambda_affine_fixed_is_not_positive
#print axioms CollatzLevel5Periodic.no_heightFreeRank
#print axioms CollatzLevel5Periodic.stableFrom_of_height_bound
