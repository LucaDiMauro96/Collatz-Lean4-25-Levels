import Mathlib

/-! Autonomous Level-9 residue sieve, assembled from audited components. -/

set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

/-! Source component: `../m6/HighOddConditional.lean`; retained under an assembly namespace. -/

namespace Assembly256.Conditional

set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

/-!
# Conditional closure for the residue-256 sieve

This component deliberately does **not** prove Collatz convergence. Its only
open mathematical input is `HighOddDensityResidue256Conjecture`, marked `[H]`.
The finite eight-step certificate and the small-input certificate are separate
interfaces, so that an integration can discharge them by computation.

The exact affine identity also proves that the subtraction-form critical
criterion is equivalent, at every time and for every input, to strict numerical
descent. Consequently the unwindowed residual hypothesis is not a hidden
non-growth or bounded-gap assertion. A bounded-gap strengthening is stated
separately.
-/

namespace CollatzResidueSieve256

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem acceleratedOrbit_add (n j k : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit (acceleratedOrbit n j) k := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep k j n

@[simp] theorem acceleratedOrbit_one (n : ℕ) :
    acceleratedOrbit n 1 = acceleratedStep n := by
  rw [show 1 = 0 + 1 by omega, acceleratedOrbit_succ, acceleratedOrbit_zero]

theorem acceleratedStep_of_even {n : ℕ} (hn : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, hn]

theorem acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  simp [acceleratedStep, hnot]

theorem two_mul_acceleratedStep_of_even {n : ℕ} (hn : Even n) :
    2 * acceleratedStep n = n := by
  rw [acceleratedStep_of_even hn]
  exact Nat.two_mul_div_two_of_even hn

theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  rw [acceleratedStep_of_odd hn]
  have heven : Even (3 * n + 1) := by
    obtain ⟨q, rfl⟩ := hn
    exact ⟨3 * q + 2, by ring⟩
  exact Nat.two_mul_div_two_of_even heven

/-- Number of odd states at times `0, ..., k-1`. -/
def orbitOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orbitOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0

/-- Exact additive correction in the affine representation of an orbit. -/
def affineCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if Odd (acceleratedOrbit n k) then
        3 * affineCorrection n k + 2 ^ k
      else affineCorrection n k

@[simp] theorem orbitOdds_zero (n : ℕ) : orbitOdds n 0 = 0 := rfl

theorem orbitOdds_succ (n k : ℕ) :
    orbitOdds n (k + 1) =
      orbitOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0 := rfl

@[simp] theorem affineCorrection_zero (n : ℕ) : affineCorrection n 0 = 0 := rfl

theorem affineCorrection_succ (n k : ℕ) :
    affineCorrection n (k + 1) =
      if Odd (acceleratedOrbit n k) then
        3 * affineCorrection n k + 2 ^ k
      else affineCorrection n k := rfl

/-- The exact natural-number affine identity, with no truncated subtraction. -/
theorem affine_identity (n k : ℕ) :
    2 ^ k * acceleratedOrbit n k =
      3 ^ orbitOdds n k * n + affineCorrection n k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hodd : Odd (acceleratedOrbit n k)
      · rw [orbitOdds_succ, affineCorrection_succ, if_pos hodd, if_pos hodd]
        have hstep := two_mul_acceleratedStep_of_odd hodd
        calc
          2 ^ (k + 1) * acceleratedOrbit n (k + 1) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by
                rw [pow_succ, acceleratedOrbit_succ]
                ring
          _ = 2 ^ k * (3 * acceleratedOrbit n k + 1) := by rw [hstep]
          _ = 3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ orbitOdds n k * n + affineCorrection n k) + 2 ^ k := by
                rw [ih]
          _ = 3 ^ (orbitOdds n k + 1) * n +
                (3 * affineCorrection n k + 2 ^ k) := by
                rw [pow_succ]
                ring
      · have heven : Even (acceleratedOrbit n k) := Nat.not_odd_iff_even.mp hodd
        rw [orbitOdds_succ, affineCorrection_succ, if_neg hodd, if_neg hodd]
        have hstep := two_mul_acceleratedStep_of_even heven
        calc
          2 ^ (k + 1) * acceleratedOrbit n (k + 1) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by
                rw [pow_succ, acceleratedOrbit_succ]
                ring
          _ = 2 ^ k * acceleratedOrbit n k := by rw [hstep]
          _ = 3 ^ orbitOdds n k * n + affineCorrection n k := ih
          _ = 3 ^ (orbitOdds n k + 0) * n + affineCorrection n k := by simp

/-- The requested eight-step survivor predicate. -/
def Survives8 (r : ℕ) : Prop := 6 ≤ orbitOdds r 8

/-- The exact critical inequality. The second conjunct is the requested
`(2^k - 3^S) * n > C(w)` in natural arithmetic. -/
def CriticalDescentAt (n k : ℕ) : Prop :=
  3 ^ orbitOdds n k < 2 ^ k ∧
    affineCorrection n k < (2 ^ k - 3 ^ orbitOdds n k) * n

/-- The critical affine criterion is exactly numerical descent, not merely a
sufficient condition. -/
theorem criticalDescentAt_iff_orbit_lt (n k : ℕ) :
    CriticalDescentAt n k ↔ acceleratedOrbit n k < n := by
  have hpow : 0 < 2 ^ k := pow_pos (by norm_num) k
  have haff := affine_identity n k
  constructor
  · rintro ⟨hcrit, hcorr⟩
    by_contra hnot
    have hnx : n ≤ acceleratedOrbit n k := Nat.le_of_not_gt hnot
    have hmul := Nat.mul_le_mul_left (2 ^ k) hnx
    have hsplit :
        (2 ^ k - 3 ^ orbitOdds n k) * n + 3 ^ orbitOdds n k * n =
          2 ^ k * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hcrit)]
    omega
  · intro hdesc
    have hmul : 2 ^ k * acceleratedOrbit n k < 2 ^ k * n :=
      (Nat.mul_lt_mul_left hpow).mpr hdesc
    have hcrit : 3 ^ orbitOdds n k < 2 ^ k := by
      by_contra hnot
      have hle : 2 ^ k ≤ 3 ^ orbitOdds n k := Nat.le_of_not_gt hnot
      have hmuln : 2 ^ k * n ≤ 3 ^ orbitOdds n k * n :=
        Nat.mul_le_mul_right n hle
      omega
    refine ⟨hcrit, ?_⟩
    have hsplit :
        (2 ^ k - 3 ^ orbitOdds n k) * n + 3 ^ orbitOdds n k * n =
          2 ^ k * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hcrit)]
    omega

/-- `[P]` Finite interface to be discharged by the exact modulo-256 table.
It says precisely that a non-survivor residue gives a large-input numerical
descent within eight accelerated steps. -/
def EightStepDescentCertificate : Prop :=
  ∀ n : ℕ, 505 ≤ n → ¬ Survives8 (n % 256) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ acceleratedOrbit n k < n

/-- `[H]` Residual conjecture. Every sufficiently large input whose current
residue survives the eight-step sieve has some later positive-time critical
prefix. No time bound and no auxiliary non-growth assertion is included.

By `criticalDescentAt_iff_orbit_lt`, this is exactly positive-time numerical
descent on the large survivor classes. -/
def HighOddDensityResidue256Conjecture : Prop :=
  ∀ n : ℕ, 505 ≤ n → Survives8 (n % 256) →
    ∃ k : ℕ, 1 ≤ k ∧ CriticalDescentAt n k

/-- Numerical-descent form of the same residual survivor-class assertion. -/
def SurvivorValueDescent : Prop :=
  ∀ n : ℕ, 505 ≤ n → Survives8 (n % 256) →
    ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n

/-- The residual affine formulation is exactly its numerical-descent form. -/
theorem highOddDensity_iff_survivorValueDescent :
    HighOddDensityResidue256Conjecture ↔ SurvivorValueDescent := by
  constructor
  · intro h n hn hsurvive
    obtain ⟨k, hk, hcrit⟩ := h n hn hsurvive
    exact ⟨k, hk, (criticalDescentAt_iff_orbit_lt n k).mp hcrit⟩
  · intro h n hn hsurvive
    obtain ⟨k, hk, hdesc⟩ := h n hn hsurvive
    exact ⟨k, hk, (criticalDescentAt_iff_orbit_lt n k).mpr hdesc⟩

/-- `[H]` A separately named bounded-gap strengthening. -/
def BoundedHighOddDensityResidue256Conjecture (W : ℕ) : Prop :=
  ∀ n : ℕ, 505 ≤ n → Survives8 (n % 256) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ W ∧ CriticalDescentAt n k

/-- The bounded-gap formulation packages a uniform `W`; the unwindowed
formulation is obtained simply by forgetting that bound. -/
theorem highOddDensity_of_bounded {W : ℕ}
    (h : BoundedHighOddDensityResidue256Conjecture W) :
    HighOddDensityResidue256Conjecture := by
  intro n hn hsurvive
  obtain ⟨k, hk, _hkW, hcrit⟩ := h n hn hsurvive
  exact ⟨k, hk, hcrit⟩

/-- `[C]` Combining the finite good-class certificate with the residual
survivor-class hypothesis gives numerical descent at every large input. -/
theorem large_value_descent_of_highOddDensity
    (hfinite : EightStepDescentCertificate)
    (hH : HighOddDensityResidue256Conjecture) :
    ∀ n : ℕ, 505 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n := by
  intro n hn
  by_cases hsurvive : Survives8 (n % 256)
  · obtain ⟨k, hk, hcrit⟩ := hH n hn hsurvive
    exact ⟨k, hk, (criticalDescentAt_iff_orbit_lt n k).mp hcrit⟩
  · obtain ⟨k, hk, _hk8, hdesc⟩ := hfinite n hn hsurvive
    exact ⟨k, hk, hdesc⟩

/-- Ordinary-kernel finite computation for the complete small base. The
actual longest first-descent time is 59 (at `n = 27`); 64 leaves margin. -/
theorem small_descent_fin (n : Fin 505) :
    3 ≤ n.val → ∃ k : Fin 65, 1 ≤ k.val ∧ acceleratedOrbit n.val k.val < n.val := by
  decide +revert

/-- `[P]` Small-input certificate, with an explicit bound of 64. -/
theorem small_value_descent {n : ℕ} (hn3 : 3 ≤ n) (hn505 : n < 505) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 64 ∧ acceleratedOrbit n k < n := by
  obtain ⟨k, hk, hdesc⟩ := small_descent_fin ⟨n, hn505⟩ hn3
  exact ⟨k.val, hk, by omega, hdesc⟩

/-- The Level-8 canonical carry/overflow non-persistence proposition. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨ acceleratedOrbit n k < n)

/-- The canonical accelerated Collatz conclusion, kept as a conclusion only. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, acceleratedOrbit n k = 1

/-- `[C]` The residual hypothesis and the two finite certificates imply the
canonical Level-8 size-or-value disjunction. -/
theorem carryOverflowNonPersistence_of_highOddDensity
    (hfinite : EightStepDescentCertificate)
    (hH : HighOddDensityResidue256Conjecture) :
    CarryOverflowNonPersistence := by
  intro n hn3
  by_cases hn505 : 505 ≤ n
  · obtain ⟨k, hk, hdesc⟩ := large_value_descent_of_highOddDensity hfinite hH n hn505
    exact ⟨k, hk, Or.inr hdesc⟩
  · obtain ⟨k, hk, _hk64, hdesc⟩ := small_value_descent hn3 (by omega)
    exact ⟨k, hk, Or.inr hdesc⟩

/-- A smaller binary size implies a smaller natural value. -/
theorem lt_of_size_lt {a b : ℕ} (h : Nat.size a < Nat.size b) : a < b := by
  by_contra hab
  have hba : b ≤ a := by omega
  exact (Nat.not_le_of_gt h) (Nat.size_le_size hba)

/-- Positive-time numerical descent at every value greater than one. -/
def StrictNumericalDescent : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ acceleratedOrbit n k < n

/-- Carry gives strict numerical descent; the value `2` is the only small case
not covered by its domain. -/
theorem strictNumericalDescent_of_carry
    (hcarry : CarryOverflowNonPersistence) : StrictNumericalDescent := by
  intro n hn
  by_cases hn2 : n = 2
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    norm_num [acceleratedOrbit, acceleratedStep]
  · obtain ⟨k, hk, hsize | hvalue⟩ := hcarry n (by omega)
    · exact ⟨k, by omega, lt_of_size_lt hsize⟩
    · exact ⟨k, by omega, hvalue⟩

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

/-- Well-founded numerical descent gives arrival at one. -/
theorem acceleratedCollatz_of_carry (hcarry : CarryOverflowNonPersistence) :
    AcceleratedCollatzConjecture := by
  have hdesc := strictNumericalDescent_of_carry hcarry
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      obtain ⟨k, _hk, hkn⟩ := hdesc n (by omega)
      obtain ⟨j, hj⟩ := ih (acceleratedOrbit n k) hkn
        (acceleratedOrbit_pos hn k)
      refine ⟨k + j, ?_⟩
      rw [acceleratedOrbit_add, hj]

/-- `[C]` Full conditional closure. This theorem has the open proposition as
an explicit argument and therefore makes no unconditional Collatz claim. -/
theorem acceleratedCollatz_of_highOddDensity
    (hfinite : EightStepDescentCertificate)
    (hH : HighOddDensityResidue256Conjecture) :
    AcceleratedCollatzConjecture :=
  acceleratedCollatz_of_carry
    (carryOverflowNonPersistence_of_highOddDensity hfinite hH)

/-- `[C]` The residual is also necessary for accelerated Collatz convergence.
The hitting time of one is positive because the input is at least 505. -/
theorem highOddDensity_of_acceleratedCollatz
    (hconv : AcceleratedCollatzConjecture) :
    HighOddDensityResidue256Conjecture := by
  intro n hn _hsurvive
  obtain ⟨k, hk⟩ := hconv n (by omega)
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  refine ⟨k, hkpos, (criticalDescentAt_iff_orbit_lt n k).mpr ?_⟩
  omega

/-- `[C]` Modulo the proved finite eight-step interface, the proposed residual
is an exact reformulation of accelerated Collatz convergence. In particular,
no additional non-growth or bounded-gap hypothesis is smuggled into the
unwindowed version. -/
theorem highOddDensity_iff_acceleratedCollatz
    (hfinite : EightStepDescentCertificate) :
    HighOddDensityResidue256Conjecture ↔ AcceleratedCollatzConjecture :=
  ⟨acceleratedCollatz_of_highOddDensity hfinite,
    highOddDensity_of_acceleratedCollatz⟩

end CollatzResidueSieve256

end Assembly256.Conditional

/-! Source component: `../m8/AffineCore.lean`; retained under an assembly namespace. -/

namespace Assembly256.Affine

set_option warningAsError true

/-!
# Affine core for the accelerated Collatz map

This file proves identities for every input; no convergence statement is assumed.
The odd-count/correction pair is defined together so that its recursion is exactly
the recursion used in the affine identity.
-/

namespace Collatz.ResidueSieve256

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The `k`-th iterate of `acceleratedStep`. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ :=
  acceleratedStep^[k] n

/-- The pair `(number of odd steps, affine correction)` along the first `k`
accelerated steps. -/
def affineState (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
      let s := affineState n k
      if Even (acceleratedOrbit n k) then s
      else (s.1 + 1, 3 * s.2 + 2 ^ k)

/-- Number of odd terms at times `0, ..., k-1`. -/
def cycleOdds (n : ℕ) (k : ℕ) : ℕ := (affineState n k).1

/-- The additive affine correction after `k` steps. -/
def affineCorrection (n : ℕ) (k : ℕ) : ℕ := (affineState n k).2

/-- The odd/even word, with `true` recording an odd term. -/
def parityWord (n : ℕ) (k : ℕ) : Fin k → Bool :=
  fun i => decide (Odd (acceleratedOrbit n i))

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := by
  rfl

@[simp] theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

@[simp] theorem affineState_zero (n : ℕ) : affineState n 0 = (0, 0) := by
  rfl

theorem affineState_succ (n : ℕ) (k : ℕ) :
    affineState n (k + 1) =
      if Even (acceleratedOrbit n k) then affineState n k
      else (cycleOdds n k + 1, 3 * affineCorrection n k + 2 ^ k) := by
  rfl

/-- The exact affine identity, including the meaningful divisibility content
which is lost if one merely reduces modulo `2^0`. -/
theorem affine_identity (n : ℕ) : ∀ k : ℕ,
    2 ^ k * acceleratedOrbit n k =
      3 ^ cycleOdds n k * n + affineCorrection n k
  | 0 => by simp [cycleOdds, affineCorrection]
  | k + 1 => by
      rw [acceleratedOrbit_succ]
      change 2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
        3 ^ (affineState n (k + 1)).1 * n + (affineState n (k + 1)).2
      rw [affineState_succ]
      split_ifs with h
      · have hstep : acceleratedStep (acceleratedOrbit n k) =
            acceleratedOrbit n k / 2 := by
          simp [acceleratedStep, h]
        rw [hstep]
        have hd : 2 ∣ acceleratedOrbit n k :=
          Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp h)
        calc
          2 ^ (k + 1) * (acceleratedOrbit n k / 2) =
              2 ^ k * (2 * (acceleratedOrbit n k / 2)) := by
                rw [pow_succ]
                ring
          _ = 2 ^ k * acceleratedOrbit n k := by
                rw [Nat.mul_div_cancel' hd]
          _ = 3 ^ cycleOdds n k * n + affineCorrection n k :=
                affine_identity n k
      · have hstep : acceleratedStep (acceleratedOrbit n k) =
            (3 * acceleratedOrbit n k + 1) / 2 := by
          simp [acceleratedStep, h]
        rw [hstep]
        have hodd : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        obtain ⟨q, hq⟩ := hodd
        have hdiv : 2 * ((3 * acceleratedOrbit n k + 1) / 2) =
            3 * acceleratedOrbit n k + 1 := by
          rw [Nat.mul_div_cancel']
          exact ⟨3 * q + 2, by omega⟩
        calc
          2 ^ (k + 1) * ((3 * acceleratedOrbit n k + 1) / 2) =
              2 ^ k * (2 * ((3 * acceleratedOrbit n k + 1) / 2)) := by
                rw [pow_succ]
                ring
          _ = 2 ^ k * (3 * acceleratedOrbit n k + 1) := by rw [hdiv]
          _ = 3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ cycleOdds n k * n + affineCorrection n k) + 2 ^ k := by
                rw [affine_identity]
          _ = 3 ^ (cycleOdds n k + 1) * n +
                (3 * affineCorrection n k + 2 ^ k) := by
                simp only [pow_succ]
                ring

/-- The affine numerator is exactly divisible by the denominator. -/
theorem affine_numerator_dvd (n : ℕ) (k : ℕ) :
    2 ^ k ∣ 3 ^ cycleOdds n k * n + affineCorrection n k := by
  exact ⟨acceleratedOrbit n k, (affine_identity n k).symm⟩

/-- The orbit is the exact quotient of the affine numerator. -/
theorem acceleratedOrbit_eq_affine_div (n : ℕ) (k : ℕ) :
    acceleratedOrbit n k =
      (3 ^ cycleOdds n k * n + affineCorrection n k) / 2 ^ k := by
  apply Nat.eq_div_of_mul_eq_left (pow_ne_zero k (by decide : 2 ≠ 0))
  rw [mul_comm]
  exact affine_identity n k

/-- The non-trivial affine congruence modulo `2^k`. -/
theorem affine_numerator_modEq (n : ℕ) (k : ℕ) :
    3 ^ cycleOdds n k * n + affineCorrection n k ≡ 0 [MOD 2 ^ k] :=
  Nat.modEq_zero_iff_dvd.mpr (affine_numerator_dvd n k)

/-- Congruence modulo two identifies the even/odd branch. -/
theorem even_iff_even_of_modEq_two {a b : ℕ} (h : a ≡ b [MOD 2]) :
    Even a ↔ Even b := by
  change a % 2 = b % 2 at h
  simp only [Nat.even_iff]
  rw [h]

/-- One step of the parity-word invariance argument.  Cancelling `2^k`
from both the congruence and its modulus leaves a congruence modulo two. -/
theorem acceleratedOrbit_modEq_two_aux {n r : ℕ} (k : ℕ)
    (h : n ≡ r [MOD 2 ^ (k + 1)])
    (hs : affineState n k = affineState r k) :
    acceleratedOrbit n k ≡ acceleratedOrbit r k [MOD 2] := by
  have hs1 : cycleOdds n k = cycleOdds r k := congrArg Prod.fst hs
  have hs2 : affineCorrection n k = affineCorrection r k := congrArg Prod.snd hs
  have hn := affine_identity n k
  have hr := affine_identity r k
  rw [← hs1, ← hs2] at hr
  have hnum := (h.mul_left (3 ^ cycleOdds n k)).add_right (affineCorrection n k)
  rw [← hn, ← hr] at hnum
  apply Nat.ModEq.mul_left_cancel' (pow_ne_zero k (by decide : 2 ≠ 0))
  simpa only [pow_succ] using hnum

/-- The complete affine state at time `k` depends only on `n` modulo `2^k`. -/
theorem affineState_eq_of_modEq (n r : ℕ) : ∀ k : ℕ,
    n ≡ r [MOD 2 ^ k] → affineState n k = affineState r k
  | 0, _ => rfl
  | k + 1, h => by
      have hprev : n ≡ r [MOD 2 ^ k] :=
        h.of_dvd (pow_dvd_pow 2 (Nat.le_succ k))
      have hs := affineState_eq_of_modEq n r k hprev
      have hs1 : cycleOdds n k = cycleOdds r k := congrArg Prod.fst hs
      have hs2 : affineCorrection n k = affineCorrection r k := congrArg Prod.snd hs
      have he : Even (acceleratedOrbit n k) ↔ Even (acceleratedOrbit r k) :=
        even_iff_even_of_modEq_two (acceleratedOrbit_modEq_two_aux k h hs)
      simp only [affineState_succ, hs, hs1, hs2, he]

/-- Odd counts are invariant on a residue class modulo `2^k`. -/
theorem cycleOdds_eq_of_modEq {n r k : ℕ} (h : n ≡ r [MOD 2 ^ k]) :
    cycleOdds n k = cycleOdds r k :=
  congrArg Prod.fst (affineState_eq_of_modEq n r k h)

/-- Affine corrections are invariant on a residue class modulo `2^k`. -/
theorem affineCorrection_eq_of_modEq {n r k : ℕ} (h : n ≡ r [MOD 2 ^ k]) :
    affineCorrection n k = affineCorrection r k :=
  congrArg Prod.snd (affineState_eq_of_modEq n r k h)

/-- A stronger orbit congruence: agreement modulo `2^k` persists after `j`
steps, with exactly `j` factors of two removed from the modulus. -/
theorem acceleratedOrbit_modEq_of_modEq {n r : ℕ} {j k : ℕ}
    (hjk : j ≤ k) (h : n ≡ r [MOD 2 ^ k]) :
    acceleratedOrbit n j ≡ acceleratedOrbit r j [MOD 2 ^ (k - j)] := by
  have hj : n ≡ r [MOD 2 ^ j] := h.of_dvd (pow_dvd_pow 2 hjk)
  have hs := affineState_eq_of_modEq n r j hj
  have hs1 : cycleOdds n j = cycleOdds r j := congrArg Prod.fst hs
  have hs2 : affineCorrection n j = affineCorrection r j := congrArg Prod.snd hs
  have hn := affine_identity n j
  have hr := affine_identity r j
  rw [← hs1, ← hs2] at hr
  have hnum := (h.mul_left (3 ^ cycleOdds n j)).add_right (affineCorrection n j)
  rw [← hn, ← hr] at hnum
  apply Nat.ModEq.mul_left_cancel' (pow_ne_zero j (by decide : 2 ≠ 0))
  have hpow : 2 ^ j * 2 ^ (k - j) = 2 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  rw [hpow]
  exact hnum

/-- Non-trivial successor-modulus form of the orbit congruence. -/
theorem acceleratedOrbit_modEq_two_of_modEq {n r k : ℕ}
    (h : n ≡ r [MOD 2 ^ (k + 1)]) :
    acceleratedOrbit n k ≡ acceleratedOrbit r k [MOD 2] := by
  simpa using acceleratedOrbit_modEq_of_modEq (j := k) (k := k + 1) (Nat.le_succ k) h

/-- Convert the standard residue representative hypothesis to `Nat.ModEq`. -/
theorem modEq_of_mod_eq_of_lt {n r m : ℕ} (hr : r < m) (h : n % m = r) :
    n ≡ r [MOD m] := by
  change n % m = r % m
  rwa [Nat.mod_eq_of_lt hr]

/-- The full length-`k` parity word is invariant modulo `2^k`. -/
theorem parityWord_eq_of_modEq {n r k : ℕ} (h : n ≡ r [MOD 2 ^ k]) :
    parityWord n k = parityWord r k := by
  funext i
  have hm := acceleratedOrbit_modEq_of_modEq (Nat.le_of_lt i.isLt) h
  have hd : 2 ∣ 2 ^ (k - i) :=
    dvd_pow_self 2 (Nat.ne_of_gt (Nat.sub_pos_of_lt i.isLt))
  have hm2 : acceleratedOrbit n i ≡ acceleratedOrbit r i [MOD 2] := hm.of_dvd hd
  change acceleratedOrbit n i % 2 = acceleratedOrbit r i % 2 at hm2
  apply decide_eq_decide.mpr
  simp only [Nat.odd_iff]
  rw [hm2]

/-- At most one odd step is counted per time index. -/
theorem cycleOdds_le (n : ℕ) : ∀ k : ℕ, cycleOdds n k ≤ k
  | 0 => by simp [cycleOdds]
  | k + 1 => by
      have ih := cycleOdds_le n k
      by_cases h : Even (acceleratedOrbit n k)
      · have hs : cycleOdds n (k + 1) = cycleOdds n k := by
          simp [cycleOdds, affineState_succ, h]
        rw [hs]
        exact Nat.le_succ_of_le ih
      · have hs : cycleOdds n (k + 1) = cycleOdds n k + 1 := by
          simp [cycleOdds, affineState_succ, h]
        rw [hs]
        exact Nat.succ_le_succ ih

/-- Sharp additive correction bound.  Equality holds for a word whose odd
steps are exactly its final `S` steps. -/
theorem affineCorrection_add_two_pow_le (n : ℕ) : ∀ k : ℕ,
    affineCorrection n k + 2 ^ k ≤
      2 ^ (k - cycleOdds n k) * 3 ^ cycleOdds n k
  | 0 => by simp [affineCorrection, cycleOdds]
  | k + 1 => by
      have ih := affineCorrection_add_two_pow_le n k
      have hS := cycleOdds_le n k
      by_cases h : Even (acceleratedOrbit n k)
      · have hs : cycleOdds n (k + 1) = cycleOdds n k := by
          simp [cycleOdds, affineState_succ, h]
        have hc : affineCorrection n (k + 1) = affineCorrection n k := by
          simp [affineCorrection, affineState_succ, h]
        rw [hs, hc]
        have hexp : k + 1 - cycleOdds n k = (k - cycleOdds n k) + 1 := by
          omega
        calc
          affineCorrection n k + 2 ^ (k + 1) ≤
              2 * (affineCorrection n k + 2 ^ k) := by
                rw [pow_succ]
                omega
          _ ≤ 2 * (2 ^ (k - cycleOdds n k) * 3 ^ cycleOdds n k) :=
            Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1 - cycleOdds n k) * 3 ^ cycleOdds n k := by
            rw [hexp, pow_succ]
            ring
      · have hs : cycleOdds n (k + 1) = cycleOdds n k + 1 := by
          simp [cycleOdds, affineState_succ, h]
        have hc : affineCorrection n (k + 1) =
            3 * affineCorrection n k + 2 ^ k := by
          simp [affineCorrection, affineState_succ, h]
        rw [hs, hc]
        have hexp : k + 1 - (cycleOdds n k + 1) = k - cycleOdds n k := by
          omega
        calc
          3 * affineCorrection n k + 2 ^ k + 2 ^ (k + 1) =
              3 * (affineCorrection n k + 2 ^ k) := by
                rw [pow_succ]
                ring
          _ ≤ 3 * (2 ^ (k - cycleOdds n k) * 3 ^ cycleOdds n k) :=
            Nat.mul_le_mul_left 3 ih
          _ = 2 ^ (k + 1 - (cycleOdds n k + 1)) * 3 ^ (cycleOdds n k + 1) := by
            rw [hexp, pow_succ]
            ring

/-- Subtractive form of the sharp correction bound. -/
theorem affineCorrection_le_sharp (n : ℕ) (k : ℕ) :
    affineCorrection n k ≤
      2 ^ (k - cycleOdds n k) * (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) := by
  have hpow : 2 ^ (k - cycleOdds n k) * 2 ^ cycleOdds n k = 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (cycleOdds_le n k)]
  rw [Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  rw [hpow]
  exact affineCorrection_add_two_pow_le n k

/-- A simple uniform correction bound, useful for deliberately coarse but
short threshold arguments. -/
theorem affineCorrection_lt_three_pow (n : ℕ) (k : ℕ) :
    affineCorrection n k < 3 ^ k := by
  have hsharp := affineCorrection_add_two_pow_le n k
  have hmul : 2 ^ (k - cycleOdds n k) * 3 ^ cycleOdds n k ≤
      3 ^ (k - cycleOdds n k) * 3 ^ cycleOdds n k :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  have hpow : 3 ^ (k - cycleOdds n k) * 3 ^ cycleOdds n k = 3 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (cycleOdds_le n k)]
  rw [hpow] at hmul
  have hpos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  omega

/-- Strict descent after a fixed word.  No hypothesis about future steps or
about Collatz convergence is made. -/
theorem acceleratedOrbit_lt_of_descent_test {n k : ℕ}
    (hpow : 3 ^ cycleOdds n k < 2 ^ k)
    (hcorrection : affineCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n) :
    acceleratedOrbit n k < n := by
  have hle : 3 ^ cycleOdds n k ≤ 2 ^ k := Nat.le_of_lt hpow
  have hdecomp :
      (2 ^ k - 3 ^ cycleOdds n k) * n + 3 ^ cycleOdds n k * n = 2 ^ k * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have hlt : 3 ^ cycleOdds n k * n + affineCorrection n k < 2 ^ k * n := by
    calc
      3 ^ cycleOdds n k * n + affineCorrection n k <
          3 ^ cycleOdds n k * n + (2 ^ k - 3 ^ cycleOdds n k) * n :=
        Nat.add_lt_add_left hcorrection _
      _ = (2 ^ k - 3 ^ cycleOdds n k) * n + 3 ^ cycleOdds n k * n := Nat.add_comm _ _
      _ = 2 ^ k * n := hdecomp
  rw [← affine_identity n k] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- The correction test is necessary as well as sufficient whenever the
power comparison holds. -/
theorem acceleratedOrbit_lt_iff_descent_test {n k : ℕ}
    (hpow : 3 ^ cycleOdds n k < 2 ^ k) :
    acceleratedOrbit n k < n ↔
      affineCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n := by
  constructor
  · intro hdescent
    have hpos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
    have hlt : 2 ^ k * acceleratedOrbit n k < 2 ^ k * n :=
      (Nat.mul_lt_mul_left hpos).mpr hdescent
    rw [affine_identity n k] at hlt
    have hle : 3 ^ cycleOdds n k ≤ 2 ^ k := Nat.le_of_lt hpow
    have hdecomp :
        (2 ^ k - 3 ^ cycleOdds n k) * n + 3 ^ cycleOdds n k * n = 2 ^ k * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    omega
  · exact acceleratedOrbit_lt_of_descent_test hpow

/-- Exact least-input form of the strict-descent test.  The right-hand side
says `n ≥ floor(C/(2^k-3^S)) + 1`. -/
theorem acceleratedOrbit_lt_iff_threshold {n k : ℕ}
    (hpow : 3 ^ cycleOdds n k < 2 ^ k) :
    acceleratedOrbit n k < n ↔
      affineCorrection n k / (2 ^ k - 3 ^ cycleOdds n k) < n := by
  rw [acceleratedOrbit_lt_iff_descent_test hpow]
  have hd : 0 < 2 ^ k - 3 ^ cycleOdds n k := Nat.sub_pos_of_lt hpow
  rw [Nat.div_lt_iff_lt_mul hd]
  simp only [Nat.mul_comm]

/-- Descent from an upper bound on the odd count and a deliberately coarse
uniform threshold. -/
theorem acceleratedOrbit_lt_of_odd_count_le {n k s : ℕ}
    (hs : cycleOdds n k ≤ s) (hpow : 3 ^ s < 2 ^ k)
    (hbound : 3 ^ k ≤ (2 ^ k - 3 ^ s) * n) :
    acceleratedOrbit n k < n := by
  have h3 : 3 ^ cycleOdds n k ≤ 3 ^ s :=
    Nat.pow_le_pow_right (by decide : 0 < 3) hs
  have hpow' : 3 ^ cycleOdds n k < 2 ^ k := lt_of_le_of_lt h3 hpow
  apply acceleratedOrbit_lt_of_descent_test hpow'
  have hd : 2 ^ k - 3 ^ s ≤ 2 ^ k - 3 ^ cycleOdds n k :=
    Nat.sub_le_sub_left h3 _
  have hmul : (2 ^ k - 3 ^ s) * n ≤ (2 ^ k - 3 ^ cycleOdds n k) * n :=
    Nat.mul_le_mul_right n hd
  have hC := affineCorrection_lt_three_pow n k
  omega

/-- A stronger uniform eight-step cutoff obtained from the sharp correction
bound.  This is still not the least global cutoff: small residue representatives
must be analysed separately to obtain that refinement. -/
theorem acceleratedOrbit_lt_eight_of_odd_count_le_five_130 {n : ℕ}
    (hodds : cycleOdds n 8 ≤ 5) (hn : 130 ≤ n) :
    acceleratedOrbit n 8 < n := by
  have h3 : 3 ^ cycleOdds n 8 ≤ 3 ^ 5 :=
    Nat.pow_le_pow_right (by decide : 0 < 3) hodds
  have hpow : 3 ^ cycleOdds n 8 < 2 ^ 8 := by
    norm_num at h3 ⊢
    omega
  apply acceleratedOrbit_lt_of_descent_test hpow
  have hsharp := affineCorrection_le_sharp n 8
  have hS := cycleOdds_le n 8
  interval_cases hval : cycleOdds n 8 <;>
    norm_num [hval] at hsharp ⊢ <;> omega

/-- The requested eight-step cutoff `505` is valid, but it is not sharp:
the sharp additive correction bound in this file gives stronger thresholds. -/
theorem acceleratedOrbit_lt_eight_of_odd_count_le_five {n : ℕ}
    (hodds : cycleOdds n 8 ≤ 5) (hn : 505 ≤ n) :
    acceleratedOrbit n 8 < n := by
  apply acceleratedOrbit_lt_of_odd_count_le hodds (by decide)
  norm_num
  omega

end Collatz.ResidueSieve256

end Assembly256.Affine

/-! Source component: `../m5/Threshold.lean`; retained under an assembly namespace. -/

namespace Assembly256.Threshold

/-!
# Exact threshold for the eight-step residue sieve

This component isolates the arithmetic reduction behind the `256`-residue
sieve. It does not assume Collatz convergence. The affine identity is an
explicit input to the generic reduction lemmas; the algebraic component of
Level 9 proves that input for the concrete accelerated orbit.

The numerically sharp threshold is `26`, not merely `505`. The uniform
correction-ratio argument gives `130`; the finitely many inputs below `130`
are checked by the ordinary Lean kernel.
-/

set_option warningAsError true
set_option maxRecDepth 10000

namespace Collatz.Level9.ResidueSieve256

/-- One division-accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The `k`-fold accelerated orbit. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ :=
  acceleratedStep^[k] n

/-- Number of odd terms visited in the first `k` accelerated steps. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      cycleOdds n k + if Even (acceleratedOrbit n k) then 0 else 1

/-- Affine correction accumulated in the first `k` accelerated steps. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let c := cycleCorrection n k
      if Even (acceleratedOrbit n k) then c else 3 * c + 2 ^ k

/-- A residue survives the eight-step sieve when its parity word has at
least six odd entries. -/
def Survives8 (r : ℕ) : Prop := 6 ≤ cycleOdds r 8

/-- If a linear upper slope is already strict at `N`, it remains strict at
every larger input. This is the uniform correction-ratio argument. -/
theorem descent_of_base {a c m N n : ℕ} (hn : N ≤ n) (ha : a ≤ m)
    (hbase : a * N + c < m * N) : a * n + c < m * n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hmul : a * d ≤ m * d := Nat.mul_le_mul_right d ha
  nlinarith

/-- Generic `130`-threshold reduction. Only the exact affine identity and a
finite base-inequality certificate are needed. -/
theorem survives_of_not_descent_130
    (odds correction : ℕ → ℕ) (U : ℕ → ℕ)
    (hAffine : ∀ n, 256 * U n =
      3 ^ odds (n % 256) * n + correction (n % 256))
    (hBase : ∀ r : Fin 256, odds r < 6 →
      3 ^ odds r * 130 + correction r < 256 * 130)
    {n : ℕ} (hn : 130 ≤ n) (hnon : n ≤ U n) : 6 ≤ odds (n % 256) := by
  by_contra hsurvives
  have hs : odds (n % 256) < 6 := Nat.lt_of_not_ge hsurvives
  let r : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
  have hpow : 3 ^ odds (n % 256) ≤ 256 := by
    calc
      3 ^ odds (n % 256) ≤ 3 ^ 5 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 256 := by decide
  have hbase := hBase r hs
  have hdescent := descent_of_base hn hpow hbase
  have hle : 256 * n ≤ 3 ^ odds (n % 256) * n + correction (n % 256) := by
    rw [← hAffine n]
    exact Nat.mul_le_mul_left 256 hnon
  exact (Nat.not_lt_of_ge hle) hdescent

/-- Ordinary-kernel certificate for the uniform correction ratio at `130`. -/
theorem baseCertificate :
    ∀ r : Fin 256, cycleOdds r 8 < 6 →
      3 ^ cycleOdds r 8 * 130 + cycleCorrection r 8 < 256 * 130 := by
  decide

/-- The sharp uniform correction-ratio bound. In rational notation this says
`C / (256 - 3^S) ≤ 1688 / 13` for every good residue. -/
theorem correctionRatioBound :
    ∀ r : Fin 256, cycleOdds r 8 < 6 →
      13 * cycleCorrection r 8 ≤
        1688 * (256 - 3 ^ cycleOdds r 8) := by
  decide

/-- The correction-ratio bound is attained at residue `248`, whose parity
word has five odd entries and correction `1688`. -/
theorem correctionRatioBound_attained :
    cycleOdds 248 8 = 5 ∧ cycleCorrection 248 8 = 1688 := by
  decide

/-- Ordinary-kernel certificate covering every small input that is not
handled by `baseCertificate`. -/
theorem smallCertificate :
    ∀ n : Fin 256, 26 ≤ n.val → n.val < 130 →
      n.val ≤ acceleratedOrbit n.val 8 →
      6 ≤ cycleOdds (n.val % 256) 8 := by
  decide

/-- Sharp reduction: above `25`, non-descent at time eight forces membership
in a surviving residue class. -/
theorem survives8_of_not_descent
    (hAffine : ∀ n, 256 * acceleratedOrbit n 8 =
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8)
    {n : ℕ} (hn : 26 ≤ n) (hnon : n ≤ acceleratedOrbit n 8) :
    Survives8 (n % 256) := by
  by_cases hlarge : 130 ≤ n
  · exact survives_of_not_descent_130
      (fun r => cycleOdds r 8) (fun r => cycleCorrection r 8)
      (acceleratedOrbit · 8) hAffine baseCertificate hlarge hnon
  · have hn256 : n < 256 := by omega
    exact smallCertificate ⟨n, hn256⟩ hn (by change n < 130; omega) hnon

/-- The requested threshold `505` is valid, but is a corollary of the sharp
threshold `26`. -/
theorem survives8_of_not_descent_505
    (hAffine : ∀ n, 256 * acceleratedOrbit n 8 =
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8)
    {n : ℕ} (hn : 505 ≤ n) (hnon : n ≤ acceleratedOrbit n 8) :
    Survives8 (n % 256) :=
  survives8_of_not_descent hAffine (by omega) hnon

/-- The threshold `26` cannot be lowered: `25` is a good residue and its
eighth accelerated iterate is `26`. -/
theorem counterexample_25 :
    acceleratedOrbit 25 8 = 26 ∧ ¬ Survives8 (25 % 256) := by
  unfold Survives8
  decide

/-- The exact list of small good-class inputs which do not descend at time
eight. -/
theorem exceptionCertificate :
    ∀ n : Fin 256, n.val ≤ acceleratedOrbit n.val 8 →
      ¬ Survives8 (n.val % 256) →
      n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 7 ∨
        n.val = 9 ∨ n.val = 18 ∨ n.val = 19 ∨ n.val = 25 := by
  unfold Survives8
  decide

/-- Surviving parity words never descend at time eight. -/
theorem not_descent_of_survives8
    (hAffine : ∀ n, 256 * acceleratedOrbit n 8 =
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8)
    {n : ℕ} (hs : Survives8 (n % 256)) :
    n ≤ acceleratedOrbit n 8 := by
  have hpow : 256 ≤ 3 ^ cycleOdds (n % 256) 8 := by
    calc
      256 ≤ 3 ^ 6 := by decide
      _ ≤ 3 ^ cycleOdds (n % 256) 8 :=
        Nat.pow_le_pow_right (by decide) hs
  have hle : 256 * n ≤ 256 * acceleratedOrbit n 8 := by
    rw [hAffine n]
    calc
      256 * n ≤ 3 ^ cycleOdds (n % 256) 8 * n :=
        Nat.mul_le_mul_right n hpow
      _ ≤ 3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8 :=
        Nat.le_add_right _ _
  exact Nat.le_of_mul_le_mul_left hle (by decide)

/-- Exact non-descent characterization, modulo the same proved affine
identity: either the residue survives or the input is one of eight explicit
small exceptions. -/
theorem not_descent_iff_survives_or_exception
    (hAffine : ∀ n, 256 * acceleratedOrbit n 8 =
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8)
    {n : ℕ} : n ≤ acceleratedOrbit n 8 ↔
      Survives8 (n % 256) ∨
        n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 7 ∨
          n = 9 ∨ n = 18 ∨ n = 19 ∨ n = 25 := by
  constructor
  · intro hnon
    by_cases hs : Survives8 (n % 256)
    · exact Or.inl hs
    · refine Or.inr ?_
      by_cases hn : n < 26
      · exact exceptionCertificate ⟨n, by omega⟩ hnon hs
      · exact False.elim (hs (survives8_of_not_descent hAffine (by omega) hnon))
  · intro h
    rcases h with hs | h
    · exact not_descent_of_survives8 hAffine hs
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Collatz.Level9.ResidueSieve256

end Assembly256.Threshold

/-! Source component: `../m2/KernelTable.lean`; retained under an assembly namespace. -/

namespace Assembly256.Table

set_option warningAsError true
set_option maxRecDepth 100000

/-! # Ordinary-kernel data for the eight-step residue sieve

This file contains only finite computations and their immediate logical
interfaces.  It makes no unconditional Collatz convergence claim.  Any use of
this finite table to treat inputs outside the finite computation must carry its
own explicitly documented hypothesis.
-/
namespace Collatz.Level9.ResidueSieve256.Kernel

/-- One accelerated Collatz step, exactly as in the common Level-9 API. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ :=
  acceleratedStep^[k] n

/-- Numerical data obtained by following one concrete parity word.
`word` has its first parity bit in the least-significant position. -/
structure ResidueProfile where
  odds : ℕ
  correction : ℕ
  word : ℕ
  terminal : ℕ
  deriving DecidableEq

/-- Reverse structural recursion for concrete affine/parity data.
If `d` describes the remaining `k` steps, then the odd-branch correction is
`2*d.correction + 3^d.odds`; this is definitionally different from the forward
recurrence used by the independent generator. -/
def residueProfile (n : ℕ) : ℕ → ResidueProfile
  | 0 => ⟨0, 0, 0, n⟩
  | k + 1 =>
      let d := residueProfile (acceleratedStep n) k
      if Even n then
        ⟨d.odds, 2 * d.correction, 2 * d.word, d.terminal⟩
      else
        ⟨d.odds + 1, 2 * d.correction + 3 ^ d.odds, 2 * d.word + 1, d.terminal⟩

/-- Number of odd inputs encountered in `k` accelerated steps. -/
def cycleOdds (n : ℕ) (k : ℕ) : ℕ :=
  (residueProfile n k).odds

/-- Affine correction in `2^k*T^k(n) = 3^(cycleOdds n k)*n + C`. -/
def affineCorrection (n : ℕ) (k : ℕ) : ℕ :=
  (residueProfile n k).correction

/-- Parity word, least-significant bit first. -/
def parityWordMask (n : ℕ) (k : ℕ) : ℕ :=
  (residueProfile n k).word

/-- [C] The eight-step class survives exactly when at least six odd inputs occur.
This is a finite classifier, not a claim that its orbit survives forever. -/
def Survives8 (r : ℕ) : Prop :=
  6 ≤ cycleOdds r 8

/-- The finite classifier has an ordinary computable decision procedure. -/
instance survives8Decidable (r : ℕ) : Decidable (Survives8 r) :=
  inferInstanceAs (Decidable (6 ≤ cycleOdds r 8))

/-- Boolean form used for efficient list filtration. -/
def survives8b (r : ℕ) : Bool :=
  decide (6 ≤ cycleOdds r 8)

/-- Boolean form of the complementary finite classifier. -/
def good8b (r : ℕ) : Bool :=
  !survives8b r

/-- Relating the executable test to its public propositional interface. -/
theorem survives8b_eq_true {r : ℕ} : survives8b r = true ↔ Survives8 r := by
  simp [survives8b, Survives8]

/-- The complementary boolean test is exact. -/
theorem good8b_eq_true {r : ℕ} : good8b r = true ↔ ¬Survives8 r := by
  simp [good8b, survives8b, Survives8]

/-- Explicit table, indexed by residue `0,...,255`. -/
def residueTable : List ResidueProfile :=
  [{ odds := 0, correction := 0, word := 0, terminal := 0 },
  { odds := 4, correction := 175, word := 85, terminal := 1 },
  { odds := 4, correction := 350, word := 170, terminal := 2 },
  { odds := 4, correction := 269, word := 163, terminal := 2 },
  { odds := 3, correction := 148, word := 84, terminal := 1 },
  { odds := 3, correction := 121, word := 81, terminal := 1 },
  { odds := 3, correction := 94, word := 70, terminal := 1 },
  { odds := 5, correction := 347, word := 151, terminal := 8 },
  { odds := 3, correction := 296, word := 168, terminal := 2 },
  { odds := 5, correction := 373, word := 93, terminal := 10 },
  { odds := 3, correction := 242, word := 162, terminal := 2 },
  { odds := 4, correction := 133, word := 75, terminal := 4 },
  { odds := 3, correction := 188, word := 140, terminal := 2 },
  { odds := 3, correction := 161, word := 137, terminal := 2 },
  { odds := 4, correction := 146, word := 46, terminal := 5 },
  { odds := 4, correction := 65, word := 15, terminal := 5 },
  { odds := 2, correction := 112, word := 80, terminal := 1 },
  { odds := 3, correction := 53, word := 37, terminal := 2 },
  { odds := 5, correction := 746, word := 186, terminal := 20 },
  { odds := 5, correction := 503, word := 179, terminal := 20 },
  { odds := 2, correction := 76, word := 68, terminal := 1 },
  { odds := 2, correction := 67, word := 65, terminal := 1 },
  { odds := 4, correction := 266, word := 150, terminal := 8 },
  { odds := 4, correction := 185, word := 135, terminal := 8 },
  { odds := 2, correction := 40, word := 24, terminal := 1 },
  { odds := 5, correction := 581, word := 205, terminal := 26 },
  { odds := 2, correction := 22, word := 18, terminal := 1 },
  { odds := 7, correction := 2903, word := 251, terminal := 242 },
  { odds := 4, correction := 292, word := 92, terminal := 10 },
  { odds := 4, correction := 211, word := 89, terminal := 10 },
  { odds := 4, correction := 130, word := 30, terminal := 10 },
  { odds := 6, correction := 697, word := 95, terminal := 91 },
  { odds := 2, correction := 224, word := 160, terminal := 2 },
  { odds := 4, correction := 143, word := 53, terminal := 11 },
  { odds := 3, correction := 106, word := 74, terminal := 4 },
  { odds := 3, correction := 79, word := 67, terminal := 4 },
  { odds := 4, correction := 412, word := 116, terminal := 13 },
  { odds := 4, correction := 331, word := 113, terminal := 13 },
  { odds := 4, correction := 250, word := 102, terminal := 13 },
  { odds := 5, correction := 251, word := 55, terminal := 38 },
  { odds := 2, correction := 152, word := 136, terminal := 2 },
  { odds := 6, correction := 1087, word := 125, terminal := 121 },
  { odds := 2, correction := 134, word := 130, terminal := 2 },
  { odds := 4, correction := 101, word := 43, terminal := 14 },
  { odds := 3, correction := 92, word := 44, terminal := 5 },
  { odds := 3, correction := 65, word := 41, terminal := 5 },
  { odds := 3, correction := 38, word := 14, terminal := 5 },
  { odds := 6, correction := 809, word := 175, terminal := 137 },
  { odds := 2, correction := 80, word := 48, terminal := 2 },
  { odds := 4, correction := 383, word := 197, terminal := 17 },
  { odds := 4, correction := 302, word := 154, terminal := 17 },
  { odds := 4, correction := 221, word := 147, terminal := 17 },
  { odds := 2, correction := 44, word := 36, terminal := 2 },
  { odds := 2, correction := 35, word := 33, terminal := 2 },
  { odds := 6, correction := 1850, word := 246, terminal := 161 },
  { odds := 6, correction := 1121, word := 231, terminal := 161 },
  { odds := 4, correction := 584, word := 184, terminal := 20 },
  { odds := 5, correction := 485, word := 173, terminal := 56 },
  { odds := 4, correction := 422, word := 178, terminal := 20 },
  { odds := 4, correction := 85, word := 27, terminal := 19 },
  { odds := 4, correction := 260, word := 60, terminal := 20 },
  { odds := 4, correction := 179, word := 57, terminal := 20 },
  { odds := 6, correction := 1394, word := 190, terminal := 182 },
  { odds := 6, correction := 665, word := 63, terminal := 182 },
  { odds := 1, correction := 64, word := 64, terminal := 1 },
  { odds := 3, correction := 37, word := 21, terminal := 7 },
  { odds := 4, correction := 286, word := 106, terminal := 22 },
  { odds := 4, correction := 205, word := 99, terminal := 22 },
  { odds := 3, correction := 212, word := 148, terminal := 8 },
  { odds := 3, correction := 185, word := 145, terminal := 8 },
  { odds := 3, correction := 158, word := 134, terminal := 8 },
  { odds := 6, correction := 977, word := 215, terminal := 206 },
  { odds := 4, correction := 824, word := 232, terminal := 26 },
  { odds := 5, correction := 437, word := 157, terminal := 71 },
  { odds := 4, correction := 662, word := 226, terminal := 26 },
  { odds := 3, correction := 23, word := 11, terminal := 8 },
  { odds := 4, correction := 500, word := 204, terminal := 26 },
  { odds := 4, correction := 419, word := 201, terminal := 26 },
  { odds := 5, correction := 502, word := 110, terminal := 76 },
  { odds := 5, correction := 259, word := 79, terminal := 76 },
  { odds := 1, correction := 16, word := 16, terminal := 1 },
  { odds := 5, correction := 797, word := 229, terminal := 80 },
  { odds := 6, correction := 2174, word := 250, terminal := 242 },
  { odds := 6, correction := 1445, word := 243, terminal := 242 },
  { odds := 1, correction := 4, word := 4, terminal := 1 },
  { odds := 1, correction := 1, word := 1, terminal := 1 },
  { odds := 4, correction := 202, word := 86, terminal := 28 },
  { odds := 4, correction := 121, word := 71, terminal := 28 },
  { odds := 3, correction := 184, word := 88, terminal := 10 },
  { odds := 4, correction := 215, word := 141, terminal := 29 },
  { odds := 3, correction := 130, word := 82, terminal := 10 },
  { odds := 6, correction := 989, word := 187, terminal := 263 },
  { odds := 3, correction := 76, word := 28, terminal := 10 },
  { odds := 3, correction := 49, word := 25, terminal := 10 },
  { odds := 5, correction := 454, word := 94, terminal := 91 },
  { odds := 5, correction := 211, word := 31, terminal := 91 },
  { odds := 2, correction := 160, word := 96, terminal := 4 },
  { odds := 5, correction := 493, word := 117, terminal := 94 },
  { odds := 3, correction := 170, word := 138, terminal := 11 },
  { odds := 3, correction := 143, word := 131, terminal := 11 },
  { odds := 3, correction := 116, word := 52, terminal := 11 },
  { odds := 3, correction := 89, word := 49, terminal := 11 },
  { odds := 3, correction := 62, word := 38, terminal := 11 },
  { odds := 7, correction := 2579, word := 247, terminal := 890 },
  { odds := 2, correction := 88, word := 72, terminal := 4 },
  { odds := 5, correction := 341, word := 61, terminal := 101 },
  { odds := 2, correction := 70, word := 66, terminal := 4 },
  { odds := 5, correction := 367, word := 107, terminal := 103 },
  { odds := 5, correction := 1148, word := 236, terminal := 107 },
  { odds := 5, correction := 905, word := 233, terminal := 107 },
  { odds := 5, correction := 662, word := 206, terminal := 107 },
  { odds := 6, correction := 745, word := 111, terminal := 319 },
  { odds := 3, correction := 304, word := 112, terminal := 13 },
  { odds := 2, correction := 7, word := 5, terminal := 4 },
  { odds := 4, correction := 238, word := 90, terminal := 37 },
  { odds := 4, correction := 157, word := 83, terminal := 37 },
  { odds := 3, correction := 196, word := 100, terminal := 13 },
  { odds := 3, correction := 169, word := 97, terminal := 13 },
  { odds := 4, correction := 170, word := 54, terminal := 38 },
  { odds := 4, correction := 89, word := 39, terminal := 38 },
  { odds := 4, correction := 520, word := 120, terminal := 40 },
  { odds := 6, correction := 1391, word := 237, terminal := 350 },
  { odds := 4, correction := 358, word := 114, terminal := 40 },
  { odds := 5, correction := 319, word := 91, terminal := 118 },
  { odds := 5, correction := 844, word := 124, terminal := 121 },
  { odds := 5, correction := 601, word := 121, terminal := 121 },
  { odds := 6, correction := 1330, word := 126, terminal := 364 },
  { odds := 7, correction := 2059, word := 127, terminal := 1093 },
  { odds := 1, correction := 128, word := 128, terminal := 2 },
  { odds := 5, correction := 653, word := 213, terminal := 125 },
  { odds := 3, correction := 74, word := 42, terminal := 14 },
  { odds := 3, correction := 47, word := 35, terminal := 14 },
  { odds := 4, correction := 572, word := 212, terminal := 44 },
  { odds := 4, correction := 491, word := 209, terminal := 44 },
  { odds := 4, correction := 410, word := 198, terminal := 44 },
  { odds := 4, correction := 73, word := 23, terminal := 43 },
  { odds := 2, correction := 56, word := 40, terminal := 5 },
  { odds := 6, correction := 1247, word := 221, terminal := 395 },
  { odds := 2, correction := 38, word := 34, terminal := 5 },
  { odds := 5, correction := 527, word := 203, terminal := 134 },
  { odds := 2, correction := 20, word := 12, terminal := 5 },
  { odds := 2, correction := 11, word := 9, terminal := 5 },
  { odds := 5, correction := 566, word := 174, terminal := 137 },
  { odds := 5, correction := 323, word := 143, terminal := 137 },
  { odds := 3, correction := 464, word := 208, terminal := 17 },
  { odds := 4, correction := 287, word := 165, terminal := 47 },
  { odds := 4, correction := 206, word := 58, terminal := 47 },
  { odds := 4, correction := 125, word := 51, terminal := 47 },
  { odds := 3, correction := 356, word := 196, terminal := 17 },
  { odds := 3, correction := 329, word := 193, terminal := 17 },
  { odds := 3, correction := 46, word := 22, terminal := 16 },
  { odds := 3, correction := 19, word := 7, terminal := 16 },
  { odds := 3, correction := 248, word := 152, terminal := 17 },
  { odds := 4, correction := 151, word := 77, terminal := 49 },
  { odds := 3, correction := 194, word := 146, terminal := 17 },
  { odds := 6, correction := 925, word := 123, terminal := 445 },
  { odds := 5, correction := 1004, word := 220, terminal := 152 },
  { odds := 5, correction := 761, word := 217, terminal := 152 },
  { odds := 5, correction := 518, word := 158, terminal := 152 },
  { odds := 7, correction := 2219, word := 223, terminal := 1367 },
  { odds := 1, correction := 32, word := 32, terminal := 2 },
  { odds := 5, correction := 557, word := 181, terminal := 155 },
  { odds := 4, correction := 446, word := 202, terminal := 53 },
  { odds := 4, correction := 365, word := 195, terminal := 53 },
  { odds := 5, correction := 1364, word := 244, terminal := 161 },
  { odds := 5, correction := 1121, word := 241, terminal := 161 },
  { odds := 5, correction := 878, word := 230, terminal := 161 },
  { odds := 6, correction := 881, word := 183, terminal := 479 },
  { odds := 1, correction := 8, word := 8, terminal := 2 },
  { odds := 7, correction := 3389, word := 253, terminal := 1457 },
  { odds := 1, correction := 2, word := 2, terminal := 2 },
  { odds := 5, correction := 431, word := 171, terminal := 164 },
  { odds := 4, correction := 404, word := 172, terminal := 56 },
  { odds := 4, correction := 323, word := 169, terminal := 56 },
  { odds := 4, correction := 242, word := 142, terminal := 56 },
  { odds := 5, correction := 227, word := 47, terminal := 167 },
  { odds := 3, correction := 368, word := 176, terminal := 20 },
  { odds := 3, correction := 85, word := 69, terminal := 19 },
  { odds := 3, correction := 58, word := 26, terminal := 19 },
  { odds := 3, correction := 31, word := 19, terminal := 19 },
  { odds := 3, correction := 260, word := 164, terminal := 20 },
  { odds := 3, correction := 233, word := 161, terminal := 20 },
  { odds := 5, correction := 574, word := 118, terminal := 175 },
  { odds := 5, correction := 331, word := 103, terminal := 175 },
  { odds := 3, correction := 152, word := 56, terminal := 20 },
  { odds := 4, correction := 119, word := 45, terminal := 59 },
  { odds := 3, correction := 98, word := 50, terminal := 20 },
  { odds := 5, correction := 383, word := 155, terminal := 179 },
  { odds := 5, correction := 908, word := 188, terminal := 182 },
  { odds := 5, correction := 665, word := 185, terminal := 182 },
  { odds := 5, correction := 422, word := 62, terminal := 182 },
  { odds := 7, correction := 2123, word := 191, terminal := 1640 },
  { odds := 2, correction := 320, word := 192, terminal := 8 },
  { odds := 4, correction := 239, word := 149, terminal := 62 },
  { odds := 5, correction := 986, word := 234, terminal := 188 },
  { odds := 5, correction := 743, word := 227, terminal := 188 },
  { odds := 2, correction := 28, word := 20, terminal := 7 },
  { odds := 2, correction := 19, word := 17, terminal := 7 },
  { odds := 2, correction := 10, word := 6, terminal := 7 },
  { odds := 5, correction := 283, word := 87, terminal := 190 },
  { odds := 3, correction := 232, word := 104, terminal := 22 },
  { odds := 4, correction := 103, word := 29, terminal := 64 },
  { odds := 3, correction := 178, word := 98, terminal := 22 },
  { odds := 4, correction := 197, word := 139, terminal := 65 },
  { odds := 3, correction := 124, word := 76, terminal := 22 },
  { odds := 3, correction := 97, word := 73, terminal := 22 },
  { odds := 6, correction := 1634, word := 238, terminal := 593 },
  { odds := 6, correction := 905, word := 207, terminal := 593 },
  { odds := 2, correction := 176, word := 144, terminal := 8 },
  { odds := 4, correction := 223, word := 101, terminal := 67 },
  { odds := 5, correction := 682, word := 122, terminal := 202 },
  { odds := 5, correction := 439, word := 115, terminal := 202 },
  { odds := 2, correction := 140, word := 132, terminal := 8 },
  { odds := 2, correction := 131, word := 129, terminal := 8 },
  { odds := 5, correction := 734, word := 214, terminal := 206 },
  { odds := 5, correction := 491, word := 199, terminal := 206 },
  { odds := 4, correction := 680, word := 216, terminal := 71 },
  { odds := 3, correction := 29, word := 13, terminal := 23 },
  { odds := 4, correction := 518, word := 210, terminal := 71 },
  { odds := 5, correction := 287, word := 59, terminal := 209 },
  { odds := 4, correction := 356, word := 156, terminal := 71 },
  { odds := 4, correction := 275, word := 153, terminal := 71 },
  { odds := 6, correction := 1490, word := 222, terminal := 638 },
  { odds := 6, correction := 761, word := 159, terminal := 638 },
  { odds := 3, correction := 608, word := 224, terminal := 26 },
  { odds := 6, correction := 1607, word := 245, terminal := 647 },
  { odds := 2, correction := 14, word := 10, terminal := 8 },
  { odds := 2, correction := 5, word := 3, terminal := 8 },
  { odds := 4, correction := 476, word := 180, terminal := 74 },
  { odds := 4, correction := 395, word := 177, terminal := 74 },
  { odds := 4, correction := 314, word := 166, terminal := 74 },
  { odds := 6, correction := 817, word := 119, terminal := 661 },
  { odds := 3, correction := 392, word := 200, terminal := 26 },
  { odds := 6, correction := 1151, word := 189, terminal := 668 },
  { odds := 3, correction := 338, word := 194, terminal := 26 },
  { odds := 6, correction := 1229, word := 235, terminal := 674 },
  { odds := 4, correction := 340, word := 108, terminal := 76 },
  { odds := 4, correction := 259, word := 105, terminal := 76 },
  { odds := 4, correction := 178, word := 78, terminal := 76 },
  { odds := 7, correction := 2363, word := 239, terminal := 2051 },
  { odds := 4, correction := 1040, word := 240, terminal := 80 },
  { odds := 3, correction := 149, word := 133, terminal := 26 },
  { odds := 5, correction := 842, word := 218, terminal := 233 },
  { odds := 5, correction := 599, word := 211, terminal := 233 },
  { odds := 4, correction := 716, word := 228, terminal := 80 },
  { odds := 4, correction := 635, word := 225, terminal := 80 },
  { odds := 5, correction := 638, word := 182, terminal := 236 },
  { odds := 5, correction := 395, word := 167, terminal := 236 },
  { odds := 5, correction := 1688, word := 248, terminal := 242 },
  { odds := 5, correction := 421, word := 109, terminal := 238 },
  { odds := 5, correction := 1202, word := 242, terminal := 242 },
  { odds := 6, correction := 1085, word := 219, terminal := 719 },
  { odds := 6, correction := 2660, word := 252, terminal := 728 },
  { odds := 6, correction := 1931, word := 249, terminal := 728 },
  { odds := 7, correction := 4118, word := 254, terminal := 2186 },
  { odds := 8, correction := 6305, word := 255, terminal := 6560 }]

/-- The complete table is certified by Lean's ordinary kernel. -/
theorem residueTable_eq :
    (List.range 256).map (fun r => residueProfile r 8) = residueTable := by
  decide

/-- Safe total lookup; `tableProfile_eq` makes the fallback irrelevant in range. -/
def tableProfile (r : ℕ) : ResidueProfile :=
  residueTable.getD r (residueProfile 0 8)

/-- Every in-range table entry agrees with the executable profile recursion. -/
theorem tableProfile_eq {r : ℕ} (hr : r < 256) :
    tableProfile r = residueProfile r 8 := by
  unfold tableProfile
  rw [← residueTable_eq, List.getD_map]
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hr]

/-- The table has exactly one entry for each residue modulo 256. -/
theorem residueTable_length : residueTable.length = 256 := by
  rw [← residueTable_eq, List.length_map, List.length_range]

/-- Explicit list of all survivor residues modulo 256. -/
def survivorResidues : List ℕ :=
  [27, 31, 41, 47, 54, 55, 62, 63, 71, 82, 83, 91, 103, 111, 121, 126, 127, 137, 155, 159, 167, 169, 191, 206, 207, 222, 223, 225, 231, 233, 235, 239, 251, 252, 253, 254, 255]

/-- Explicit list of all complementary (good) residues modulo 256. -/
def goodResidues : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 156, 157, 158, 160, 161, 162, 163, 164, 165, 166, 168, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 224, 226, 227, 228, 229, 230, 232, 234, 236, 237, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250]

/-- Ordinary-kernel certificate for the survivor filtration. -/
theorem survivor_filter_eq :
    (List.range 256).filter survives8b = survivorResidues := by
  decide

/-- Ordinary-kernel certificate for the complementary filtration. -/
theorem good_filter_eq :
    (List.range 256).filter good8b = goodResidues := by
  decide

/-- Exact count of survivor classes. -/
theorem survivor_count : survivorResidues.length = 37 := by
  decide

/-- Exact count of good classes. -/
theorem good_count : goodResidues.length = 219 := by
  decide

/-- The computed survivor filtration itself has exactly 37 entries. -/
theorem survivor_filter_count :
    ((List.range 256).filter survives8b).length = 37 := by
  rw [survivor_filter_eq, survivor_count]

/-- The computed good filtration itself has exactly 219 entries. -/
theorem good_filter_count :
    ((List.range 256).filter good8b).length = 219 := by
  rw [good_filter_eq, good_count]

/-- Membership interface, including the necessary range bound. -/
theorem mem_survivorResidues_iff (r : ℕ) :
    r ∈ survivorResidues ↔ r < 256 ∧ Survives8 r := by
  rw [← survivor_filter_eq]
  simp [List.mem_filter, survives8b, Survives8]

/-- Membership interface for good classes. -/
theorem mem_goodResidues_iff (r : ℕ) :
    r ∈ goodResidues ↔ r < 256 ∧ ¬Survives8 r := by
  rw [← good_filter_eq]
  simp [List.mem_filter, good8b, survives8b, Survives8]

/-- Convenient bounded-residue formulation. -/
theorem survives8_iff_mem {r : ℕ} (hr : r < 256) :
    Survives8 r ↔ r ∈ survivorResidues := by
  rw [mem_survivorResidues_iff]
  simp [hr]

/-- The classifier on an arbitrary natural is read off at `n % 256`. -/
theorem survives8_mod_iff (n : ℕ) :
    Survives8 (n % 256) ↔ n % 256 ∈ survivorResidues := by
  exact survives8_iff_mem (Nat.mod_lt n (by decide))

/-- The two explicit class lists have no duplicate entries. -/
theorem survivorResidues_nodup : survivorResidues.Nodup := by
  decide

theorem goodResidues_nodup : goodResidues.Nodup := by
  decide

end Collatz.Level9.ResidueSieve256.Kernel

end Assembly256.Table

/-! Source component: `../m1/SizeCage.lean`; retained under an assembly namespace. -/

namespace Assembly256.Cage

/-!
# Fixed-size-band descent cages

This file isolates the induction needed to turn numerical descent inside one
binary-size band into an eventual strict `Nat.size` descent.  The map is
arbitrary.  In particular, no one-step decrease, no size non-increase along
intermediate iterates, and no choice of consecutive descent times is assumed.

The hypotheses here are proof obligations, not proved Collatz assertions.
-/

set_option warningAsError true

namespace CollatzResidueSieve256.SizeCage

/-- The binary band with most-significant-bit index `s - 1`.  For positive
`s`, this is equivalent to `2 ^ (s - 1) ≤ n < 2 ^ s`. -/
def InSizeBand (s n : ℕ) : Prop := Nat.size n = s

/-- [H] Every value in the fixed size band has some positive-time strict
numerical descent.  The quantification over every band value is essential:
the induction restarts at the smaller value returned by the previous step. -/
def NumericalDescentCage (f : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ m, InSizeBand s m → ∃ k, 1 ≤ k ∧ f^[k] m < m

/-- [H] The size-or-value disjunction, restricted to one fixed size band.
This is the exact cage form needed by the induction; the numerical-only
version implies it by choosing the right disjunct. -/
def CarryCage (f : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ m, InSizeBand s m → ∃ k, 1 ≤ k ∧
    (Nat.size (f^[k] m) < Nat.size m ∨ f^[k] m < m)

/-- [C] A numerical-descent cage is a carry cage. -/
theorem CarryCage.ofNumericalDescent {f : ℕ → ℕ} {s : ℕ}
    (h : NumericalDescentCage f s) : CarryCage f s := by
  intro m hm
  obtain ⟨k, hk, hdesc⟩ := h m hm
  exact ⟨k, hk, Or.inr hdesc⟩

/-- For positive `s`, membership in size band `s` has the stated explicit
power-of-two bounds. -/
theorem size_eq_of_band_bounds {s n : ℕ} (hs : 1 ≤ s)
    (hlower : 2 ^ (s - 1) ≤ n) (hupper : n < 2 ^ s) :
    Nat.size n = s := by
  have hlo : s - 1 < Nat.size n := Nat.lt_size.mpr hlower
  have hhi : Nat.size n ≤ s := Nat.size_le.mpr hupper
  omega

/-- A value of size `s` lies between the stated consecutive powers of two. -/
theorem band_bounds_of_size_eq {s n : ℕ} (hs : 1 ≤ s)
    (hn : Nat.size n = s) :
    2 ^ (s - 1) ≤ n ∧ n < 2 ^ s := by
  constructor
  · apply Nat.lt_size.mp
    omega
  · apply Nat.size_le.mp
    omega

/-- [C] A fixed-band carry cage gives a positive-time strict size descent.
Individual iterates may leave the band in either direction.  If a certificate
returns a smaller value of the same size, strong induction on that value
supplies the rest of the path; otherwise the size drop is already present. -/
theorem exists_size_descent_of_carryCage {f : ℕ → ℕ} {s : ℕ}
    (hcage : CarryCage f s) :
    ∀ n, InSizeBand s n → ∃ k, 1 ≤ k ∧ Nat.size (f^[k] n) < Nat.size n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      obtain ⟨k, hk, hsize | hvalue⟩ := hcage n hn
      · exact ⟨k, hk, hsize⟩
      · by_cases hxsize : Nat.size (f^[k] n) < Nat.size n
        · exact ⟨k, hk, hxsize⟩
        · have hxband : InSizeBand s (f^[k] n) := by
            have hle : Nat.size (f^[k] n) ≤ Nat.size n :=
              Nat.size_le_size (Nat.le_of_lt hvalue)
            unfold InSizeBand at hn ⊢
            omega
          obtain ⟨j, hj, hjdesc⟩ := ih _ hvalue hxband
          refine ⟨j + k, by omega, ?_⟩
          rw [Function.iterate_add_apply]
          exact hjdesc.trans_le (Nat.size_le_size (Nat.le_of_lt hvalue))

/-- [C] Numerical descent at every value of a fixed size band is enough for an
eventual size drop.  The numerical decreases used in the proof need not be
consecutive in the original orbit. -/
theorem exists_size_descent_of_numericalDescentCage {f : ℕ → ℕ} {s : ℕ}
    (hcage : NumericalDescentCage f s) :
    ∀ n, InSizeBand s n → ∃ k, 1 ≤ k ∧ Nat.size (f^[k] n) < Nat.size n :=
  exists_size_descent_of_carryCage (CarryCage.ofNumericalDescent hcage)

/-- [C] Stronger value formulation: the final iterate lies below the entire
initial size band, not merely below its initial value. -/
theorem exists_iterate_below_band {f : ℕ → ℕ} {s : ℕ} (hs : 1 ≤ s)
    (hcage : CarryCage f s) {n : ℕ} (hn : InSizeBand s n) :
    ∃ k, 1 ≤ k ∧ f^[k] n < 2 ^ (s - 1) := by
  obtain ⟨k, hk, hdesc⟩ := exists_size_descent_of_carryCage hcage n hn
  refine ⟨k, hk, Nat.size_le.mp ?_⟩
  unfold InSizeBand at hn
  omega

/-- [H] Bounded-gap numerical descent at every value of one size band. -/
def BoundedNumericalDescentCage (f : ℕ → ℕ) (s B : ℕ) : Prop :=
  ∀ m, InSizeBand s m → ∃ k, 1 ≤ k ∧ k ≤ B ∧ f^[k] m < m

/-- [H] The bounded-gap version of a carry cage.  Each restart uses a
positive-time certificate of length at most `B`; intermediate iterates remain
completely unrestricted. -/
def BoundedCarryCage (f : ℕ → ℕ) (s B : ℕ) : Prop :=
  ∀ m, InSizeBand s m → ∃ k, 1 ≤ k ∧ k ≤ B ∧
    (Nat.size (f^[k] m) < Nat.size m ∨ f^[k] m < m)

/-- [C] Bounded numerical descent supplies the right branch of a bounded
carry cage. -/
theorem BoundedCarryCage.ofNumericalDescent {f : ℕ → ℕ} {s B : ℕ}
    (h : BoundedNumericalDescentCage f s B) : BoundedCarryCage f s B := by
  intro m hm
  obtain ⟨k, hk, hkB, hdesc⟩ := h m hm
  exact ⟨k, hk, hkB, Or.inr hdesc⟩

/-- [C] Forgetting the explicit gap bound recovers the unbounded cage. -/
theorem BoundedCarryCage.carryCage {f : ℕ → ℕ} {s B : ℕ}
    (h : BoundedCarryCage f s B) : CarryCage f s := by
  intro m hm
  obtain ⟨k, hk, _hkB, hdesc⟩ := h m hm
  exact ⟨k, hk, hdesc⟩

/-- [C] Assemble a band cage from a threshold.  Above `N₀` only strict
numerical descent is required.  Below `N₀`, a separate finite certificate may
use either branch of the canonical size-or-value disjunction. -/
theorem carryCage_of_threshold {f : ℕ → ℕ} {s N₀ : ℕ}
    (hlarge : ∀ m, InSizeBand s m → N₀ ≤ m →
      ∃ k, 1 ≤ k ∧ f^[k] m < m)
    (hsmall : ∀ m, InSizeBand s m → m < N₀ → ∃ k, 1 ≤ k ∧
      (Nat.size (f^[k] m) < Nat.size m ∨ f^[k] m < m)) :
    CarryCage f s := by
  intro m hm
  by_cases hN : N₀ ≤ m
  · obtain ⟨k, hk, hdesc⟩ := hlarge m hm hN
    exact ⟨k, hk, Or.inr hdesc⟩
  · exact hsmall m hm (Nat.lt_of_not_ge hN)

/-- [C] A bounded-gap cage gives an explicit time bound.  At most
`n - 2 ^ (s - 1) + 1` selected numerical descents are needed before the value
leaves the band.  The selected descent endpoints are consecutive in the
auxiliary restart sequence, but generally nonconsecutive in the original
orbit. -/
theorem exists_bounded_size_descent_of_boundedCarryCage {f : ℕ → ℕ} {s B : ℕ}
    (hs : 1 ≤ s) (hcage : BoundedCarryCage f s B) :
    ∀ n, InSizeBand s n → ∃ k, 1 ≤ k ∧ k ≤ B * (n - 2 ^ (s - 1) + 1) ∧
      Nat.size (f^[k] n) < Nat.size n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      have hinitial : ∀ k, k ≤ B → k ≤ B * (n - 2 ^ (s - 1) + 1) := by
        intro k hk
        exact hk.trans (by
          simpa using Nat.mul_le_mul_left B
            (show 1 ≤ n - 2 ^ (s - 1) + 1 by omega))
      obtain ⟨k, hk, hkB, hsize | hvalue⟩ := hcage n hn
      · exact ⟨k, hk, hinitial k hkB, hsize⟩
      · by_cases hxsize : Nat.size (f^[k] n) < Nat.size n
        · exact ⟨k, hk, hinitial k hkB, hxsize⟩
        · have hxband : InSizeBand s (f^[k] n) := by
            have hle : Nat.size (f^[k] n) ≤ Nat.size n :=
              Nat.size_le_size (Nat.le_of_lt hvalue)
            unfold InSizeBand at hn ⊢
            omega
          have hxlower : 2 ^ (s - 1) ≤ f^[k] n :=
            (band_bounds_of_size_eq hs hxband).1
          obtain ⟨j, hj, hjB, hjdesc⟩ := ih _ hvalue hxband
          refine ⟨j + k, by omega, ?_, ?_⟩
          · calc
              j + k ≤ B * (f^[k] n - 2 ^ (s - 1) + 1) + B :=
                Nat.add_le_add hjB hkB
              _ = B * (f^[k] n - 2 ^ (s - 1) + 2) := by ring
              _ ≤ B * (n - 2 ^ (s - 1) + 1) :=
                Nat.mul_le_mul_left B (by omega)
          · rw [Function.iterate_add_apply]
            exact hjdesc.trans_le (Nat.size_le_size (Nat.le_of_lt hvalue))

/-- [C] Bounded-gap numerical descent therefore yields bounded final size
descent. -/
theorem exists_bounded_size_descent_of_boundedNumericalDescentCage
    {f : ℕ → ℕ} {s B : ℕ} (hs : 1 ≤ s)
    (hcage : BoundedNumericalDescentCage f s B) :
    ∀ n, InSizeBand s n → ∃ k, 1 ≤ k ∧ k ≤ B * (n - 2 ^ (s - 1) + 1) ∧
      Nat.size (f^[k] n) < Nat.size n :=
  exists_bounded_size_descent_of_boundedCarryCage hs
    (BoundedCarryCage.ofNumericalDescent hcage)

/-- [C] Bounded size descent also has the explicit below-the-band value
conclusion, with the same time bound. -/
theorem exists_bounded_iterate_below_band {f : ℕ → ℕ} {s B : ℕ} (hs : 1 ≤ s)
    (hcage : BoundedCarryCage f s B) {n : ℕ} (hn : InSizeBand s n) :
    ∃ k, 1 ≤ k ∧ k ≤ B * (n - 2 ^ (s - 1) + 1) ∧
      f^[k] n < 2 ^ (s - 1) := by
  obtain ⟨k, hk, hkB, hdesc⟩ :=
    exists_bounded_size_descent_of_boundedCarryCage hs hcage n hn
  refine ⟨k, hk, hkB, Nat.size_le.mp ?_⟩
  unfold InSizeBand at hn
  omega

/-- [H] The much stronger one-step cage is sufficient but not necessary. -/
def OneStepNumericalDescentCage (f : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ m, InSizeBand s m → f m < m

/-- [C] One-step descent is a special case of an arbitrary-time cage. -/
theorem NumericalDescentCage.ofOneStep {f : ℕ → ℕ} {s : ℕ}
    (h : OneStepNumericalDescentCage f s) : NumericalDescentCage f s := by
  intro m hm
  exact ⟨1, le_rfl, by simpa using h m hm⟩

/-- A deliberately size-increasing intermediate step is compatible with the
cage: `2 ↦ 4 ↦ 0`, while `3 ↦ 0`. -/
private def jumpThenZero (n : ℕ) : ℕ := if n = 2 then 4 else 0

private theorem jumpThenZero_cage : NumericalDescentCage jumpThenZero 2 := by
  intro m hm
  have hb := band_bounds_of_size_eq (s := 2) (by omega) hm
  have hm' : m = 2 ∨ m = 3 := by
    norm_num at hb
    omega
  rcases hm' with rfl | rfl
  · exact ⟨2, by omega, by decide⟩
  · exact ⟨1, by omega, by decide⟩

/-- The cage conclusion holds even though its first step from `2` strictly
increases binary size. -/
private theorem jumpThenZero_sizeDrop_and_increase :
    Nat.size 2 < Nat.size (jumpThenZero 2) ∧
      ¬ OneStepNumericalDescentCage jumpThenZero 2 ∧
      ∃ k, 1 ≤ k ∧ Nat.size (jumpThenZero^[k] 2) < Nat.size 2 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hone
    exact (by decide : ¬ jumpThenZero 2 < 2) (hone 2 rfl)
  · exact exists_size_descent_of_numericalDescentCage jumpThenZero_cage 2 rfl

/-- Numerical descent at just the initial point does not imply size descent.
The constant-two map gives `3 ↦ 2`, a numerical decrease inside size band
`2`, but every positive iterate is `2`. -/
private def constantTwo (_ : ℕ) : ℕ := 2

private theorem initial_numerical_descent_is_not_a_cage :
    (∃ k, 1 ≤ k ∧ constantTwo^[k] 3 < 3) ∧
      ¬ (∃ k, 1 ≤ k ∧ Nat.size (constantTwo^[k] 3) < Nat.size 3) := by
  constructor
  · exact ⟨1, by omega, by decide⟩
  · rintro ⟨k, hk, hdesc⟩
    cases k with
    | zero => omega
    | succ j =>
        simp [constantTwo, Function.iterate_succ_apply'] at hdesc
        exact (by decide : ¬ Nat.size 2 < Nat.size 3) hdesc

/-- Replacing strict numerical descent by non-strict descent makes the cage
useless: the identity map satisfies the former in band `2`, but `3` never has
a size drop. -/
private theorem nonstrict_descent_is_insufficient :
    (∀ m, InSizeBand 2 m → ∃ k, 1 ≤ k ∧ id^[k] m ≤ m) ∧
      ¬ (∀ m, InSizeBand 2 m →
        ∃ k, 1 ≤ k ∧ Nat.size (id^[k] m) < Nat.size m) := by
  constructor
  · intro m _hm
    exact ⟨1, le_rfl, by simp⟩
  · intro h
    obtain ⟨k, _hk, hdesc⟩ := h 3 rfl
    simp at hdesc

end CollatzResidueSieve256.SizeCage

end Assembly256.Cage

/-! Source component: `../m3/LevelCompatibility.lean`; retained under an assembly namespace. -/

namespace Assembly256.Compatibility

set_option warningAsError true

/-!
# Dyadic level compatibility for the accelerated Collatz sieve

This component contains no open residual hypothesis and no Collatz convergence
claim.  In particular, there are no `[H]` assumptions or `[C]` conjectures.
The main theorem keeps track of the modulus after every accelerated step:
congruence modulo `2 ^ (r + d)` at time zero gives congruence modulo `2 ^ d`
at time `r`.  Thus the `MOD 2^0` assertion at time `r` is only the endpoint of
a stronger family of exact congruences.
-/

namespace CollatzResidueSieve256

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem acceleratedOrbit_succ' (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

theorem acceleratedStep_of_even {n : ℕ} (hn : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, hn]

theorem acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  simp [acceleratedStep, hnot]

theorem two_mul_acceleratedStep_of_even {n : ℕ} (hn : Even n) :
    2 * acceleratedStep n = n := by
  rw [acceleratedStep_of_even hn]
  exact Nat.two_mul_div_two_of_even hn

theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  rw [acceleratedStep_of_odd hn]
  have heven : Even (3 * n + 1) := by
    obtain ⟨q, rfl⟩ := hn
    exact ⟨3 * q + 2, by ring⟩
  exact Nat.two_mul_div_two_of_even heven

/-- One step consumes exactly one dyadic bit. -/
theorem acceleratedStep_modEq {n m M : ℕ} (h : n ≡ m [MOD 2 * M]) :
    acceleratedStep n ≡ acceleratedStep m [MOD M] := by
  have hpar : n % 2 = m % 2 := by
    have h' : n ≡ m [MOD M * 2] := by
      simpa [Nat.mul_comm] using h
    exact h'.of_mul_left M
  by_cases hn : Even n
  · have hm : Even m := by
      rw [Nat.even_iff] at hn ⊢
      rwa [← hpar]
    apply Nat.ModEq.mul_left_cancel' (m := M) (by decide : 2 ≠ 0)
    rw [two_mul_acceleratedStep_of_even hn, two_mul_acceleratedStep_of_even hm]
    exact h
  · have hnodd : Odd n := Nat.not_even_iff_odd.mp hn
    have hmodd : Odd m := by
      rw [Nat.odd_iff] at hnodd ⊢
      rwa [← hpar]
    apply Nat.ModEq.mul_left_cancel' (m := M) (by decide : 2 ≠ 0)
    rw [two_mul_acceleratedStep_of_odd hnodd, two_mul_acceleratedStep_of_odd hmodd]
    exact (h.mul_left 3).add_right 1

/-- After `r` steps, exactly `r` dyadic bits have been consumed. -/
theorem acceleratedOrbit_modEq_full (n m r d : ℕ)
    (h : n ≡ m [MOD 2 ^ (r + d)]) :
    acceleratedOrbit n r ≡ acceleratedOrbit m r [MOD 2 ^ d] := by
  induction r generalizing n m with
  | zero => simpa using h
  | succ r ih =>
      rw [acceleratedOrbit_succ', acceleratedOrbit_succ']
      apply ih
      apply acceleratedStep_modEq
      simpa [Nat.succ_add, pow_succ, Nat.mul_comm] using h

/-- Prefix form of `acceleratedOrbit_modEq_full`. -/
theorem acceleratedOrbit_modEq_of_le {n m r j : ℕ} (hj : j ≤ r)
    (h : n ≡ m [MOD 2 ^ r]) :
    acceleratedOrbit n j ≡ acceleratedOrbit m j [MOD 2 ^ (r - j)] := by
  apply acceleratedOrbit_modEq_full n m j (r - j)
  simpa [Nat.add_sub_of_le hj] using h

/-- Before the last certified bit is consumed, orbit parity is invariant. -/
theorem acceleratedOrbit_parity_eq {n m r j : ℕ} (hj : j < r)
    (h : n ≡ m [MOD 2 ^ r]) :
    acceleratedOrbit n j % 2 = acceleratedOrbit m j % 2 := by
  have ho := acceleratedOrbit_modEq_of_le (Nat.le_of_lt hj) h
  exact ho.of_dvd (dvd_pow_self 2 (Nat.ne_of_gt (Nat.sub_pos_of_lt hj)))

/-- The LSB-first parity word, with `true` recording an odd term. -/
def parityWord (n : ℕ) (k : ℕ) : Fin k → Bool :=
  fun i => decide (Odd (acceleratedOrbit n i))

/-- The full parity word is invariant on a dyadic residue class. -/
theorem parityWord_eq_of_modEq {n m k : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    parityWord n k = parityWord m k := by
  funext i
  simp only [parityWord, Nat.odd_iff]
  rw [acceleratedOrbit_parity_eq i.isLt h]

/-- Restriction of a parity word to a prefix. -/
def parityWordPrefix {l k : ℕ} (h : l ≤ k) (w : Fin k → Bool) : Fin l → Bool :=
  fun i => w ⟨i, Nat.lt_of_lt_of_le i.isLt h⟩

/-- Prefix restriction commutes with taking a parity word. -/
theorem parityWordPrefix_parityWord {n l k : ℕ} (h : l ≤ k) :
    parityWordPrefix h (parityWord n k) = parityWord n l := by
  rfl

/-- Canonical representative of a dyadic residue class. -/
def dyadicResidue (k n : ℕ) : ℕ := n % 2 ^ k

/-- Restriction of canonical residue maps along the dyadic hierarchy. -/
theorem dyadicResidue_restrict {n l k : ℕ} (h : l ≤ k) :
    dyadicResidue l (dyadicResidue k n) = dyadicResidue l n := by
  exact Nat.mod_mod_of_dvd n (pow_dvd_pow 2 h)

/-- `Nat.ModEq` is equality of canonical dyadic representatives. -/
theorem modEq_two_pow_iff {n m k : ℕ} :
    n ≡ m [MOD 2 ^ k] ↔ dyadicResidue k n = dyadicResidue k m := by
  rfl

/-- A dyadic fiber is determined exactly by its residue and quotient coordinates. -/
theorem eq_of_dyadicResidue_eq_and_div_eq {n m k : ℕ}
    (hr : dyadicResidue k n = dyadicResidue k m)
    (hq : n / 2 ^ k = m / 2 ^ k) : n = m := by
  exact Nat.ext_div_modEq hq hr

@[simp] theorem residue256_to64 (n : ℕ) : (n % 256) % 64 = n % 64 := by
  exact Nat.mod_mod_of_dvd n (by decide)

@[simp] theorem residue64_to16 (n : ℕ) : (n % 64) % 16 = n % 16 := by
  exact Nat.mod_mod_of_dvd n (by decide)

/-- The nontrivial part of the canonical chain MOD 256 → MOD 64 → MOD 16. -/
theorem residue256_to64_to16 (n : ℕ) : ((n % 256) % 64) % 16 = n % 16 := by
  rw [residue256_to64, residue64_to16]

/-- The final MOD 1 map is trivial and is deliberately separate from the chain above. -/
theorem residue16_to1 (n : ℕ) : (n % 16) % 1 = n % 1 := by
  simp only [Nat.mod_one]

/-- A MOD 16 certificate determines the four-bit parity word. -/
theorem parityWord4_eq_of_mod16 {n m : ℕ} (h : n % 16 = m % 16) :
    parityWord n 4 = parityWord m 4 := by
  apply parityWord_eq_of_modEq
  simpa [Nat.ModEq] using h

/-- A MOD 64 certificate determines the six-bit parity word. -/
theorem parityWord6_eq_of_mod64 {n m : ℕ} (h : n % 64 = m % 64) :
    parityWord n 6 = parityWord m 6 := by
  apply parityWord_eq_of_modEq
  simpa [Nat.ModEq] using h

/-- A MOD 256 certificate determines the eight-bit parity word. -/
theorem parityWord8_eq_of_mod256 {n m : ℕ} (h : n % 256 = m % 256) :
    parityWord n 8 = parityWord m 8 := by
  apply parityWord_eq_of_modEq
  simpa [Nat.ModEq] using h

/-- The number of odd steps in a prefix. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

/-- The complete odd count at time `k` depends only on the residue modulo `2^k`. -/
theorem cycleOdds_eq_of_modEq {n m k : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    cycleOdds n k = cycleOdds m k := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
      have hpre : n ≡ m [MOD 2 ^ k] :=
        h.of_dvd (pow_dvd_pow 2 (Nat.le_succ k))
      have hlast : acceleratedOrbit n k % 2 = acceleratedOrbit m k % 2 :=
        acceleratedOrbit_parity_eq (by omega) h
      simp only [cycleOdds]
      rw [ih hpre, hlast]

/-- A generic six-odd-step threshold at time `k`. -/
def SurvivesAt (n k : ℕ) : Prop := 6 ≤ cycleOdds n k

/-- The level-eight survivor predicate. -/
def Survives8 (r : ℕ) : Prop := SurvivesAt r 8

theorem survivesAt_iff_of_modEq {n m k : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    SurvivesAt n k ↔ SurvivesAt m k := by
  simp only [SurvivesAt, cycleOdds_eq_of_modEq h]

/-- A predicate constant on residue classes modulo `2^k`. -/
def ResidueStable (k : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ ⦃n m : ℕ⦄, n ≡ m [MOD 2 ^ k] → (P n ↔ P m)

theorem survivesAt_residueStable (k : ℕ) :
    ResidueStable k (fun n => SurvivesAt n k) := by
  intro n m h
  exact survivesAt_iff_of_modEq h

/-- A certificate at a coarser level remains valid at every finer level. -/
theorem residueStable_mono {P : ℕ → Prop} {l k : ℕ} (hlk : l ≤ k)
    (hP : ResidueStable l P) : ResidueStable k P := by
  intro n m h
  exact hP (h.of_dvd (pow_dvd_pow 2 hlk))

/-- A residue-stable predicate is decided by its canonical representative. -/
theorem residueStable_iff_mod {P : ℕ → Prop} {k : ℕ}
    (hP : ResidueStable k P) (n : ℕ) : P n ↔ P (n % 2 ^ k) := by
  exact hP (Nat.mod_modEq n (2 ^ k)).symm

/-- Any two inputs in the same MOD 256 fiber have the same survivor status. -/
theorem survives8_iff_of_mod256 {n m : ℕ} (h : n % 256 = m % 256) :
    Survives8 n ↔ Survives8 m := by
  apply survivesAt_iff_of_modEq
  simpa [Nat.ModEq] using h

/-- `Survives8` is exactly a property of the residue modulo 256. -/
theorem survives8_iff_mod256 (n : ℕ) : Survives8 n ↔ Survives8 (n % 256) := by
  change SurvivesAt n 8 ↔ SurvivesAt (n % 256) 8
  apply survivesAt_iff_of_modEq
  norm_num [Nat.ModEq]

/-- MOD 256 inputs still have a nontrivial MOD 16 orbit certificate at time four. -/
theorem mod256_orbit4_mod16 {n m : ℕ} (h : n % 256 = m % 256) :
    acceleratedOrbit n 4 % 16 = acceleratedOrbit m 4 % 16 := by
  have h' : n ≡ m [MOD 2 ^ 8] := by simpa [Nat.ModEq] using h
  have ho := acceleratedOrbit_modEq_of_le (r := 8) (j := 4) (by omega) h'
  simpa [Nat.ModEq] using ho

/-- MOD 256 inputs still have a nontrivial MOD 4 orbit certificate at time six. -/
theorem mod256_orbit6_mod4 {n m : ℕ} (h : n % 256 = m % 256) :
    acceleratedOrbit n 6 % 4 = acceleratedOrbit m 6 % 4 := by
  have h' : n ≡ m [MOD 2 ^ 8] := by simpa [Nat.ModEq] using h
  have ho := acceleratedOrbit_modEq_of_le (r := 8) (j := 6) (by omega) h'
  simpa [Nat.ModEq] using ho

/-- A MOD 64 certificate gives MOD 4 after four steps. -/
theorem mod64_orbit4_mod4 {n m : ℕ} (h : n % 64 = m % 64) :
    acceleratedOrbit n 4 % 4 = acceleratedOrbit m 4 % 4 := by
  have h' : n ≡ m [MOD 2 ^ 6] := by simpa [Nat.ModEq] using h
  have ho := acceleratedOrbit_modEq_of_le (r := 6) (j := 4) (by omega) h'
  simpa [Nat.ModEq] using ho

/-- A MOD 16 certificate gives MOD 4 after two steps. -/
theorem mod16_orbit2_mod4 {n m : ℕ} (h : n % 16 = m % 16) :
    acceleratedOrbit n 2 % 4 = acceleratedOrbit m 2 % 4 := by
  have h' : n ≡ m [MOD 2 ^ 4] := by simpa [Nat.ModEq] using h
  have ho := acceleratedOrbit_modEq_of_le (r := 4) (j := 2) (by omega) h'
  simpa [Nat.ModEq] using ho

/-- The literal time-eight MOD `2^0` conclusion is trivial and is kept separate. -/
theorem mod256_orbit8_mod1 (n m : ℕ) :
    acceleratedOrbit n 8 % 2 ^ 0 = acceleratedOrbit m 8 % 2 ^ 0 := by
  simp only [pow_zero, Nat.mod_one]

/-- MOD 64 does not determine `Survives8`; the missing two bits matter. -/
theorem mod64_does_not_determine_survives8 :
    7 % 64 = 71 % 64 ∧ ¬ Survives8 7 ∧ Survives8 71 := by
  norm_num [Survives8, SurvivesAt, cycleOdds, acceleratedOrbit, acceleratedStep,
    Function.iterate_succ_apply']

/-- Exact transport of an affine identity along a dyadic fiber. -/
theorem acceleratedOrbit_eq_add_of_affine {n m q k S C : ℕ}
    (hn : 2 ^ k * acceleratedOrbit n k = 3 ^ S * n + C)
    (hm : 2 ^ k * acceleratedOrbit m k = 3 ^ S * m + C)
    (hnm : n = m + 2 ^ k * q) :
    acceleratedOrbit n k = acceleratedOrbit m k + 3 ^ S * q := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) k)
  calc
    2 ^ k * acceleratedOrbit n k = 3 ^ S * n + C := hn
    _ = 3 ^ S * (m + 2 ^ k * q) + C := by rw [← hnm]
    _ = (3 ^ S * m + C) + 2 ^ k * (3 ^ S * q) := by ring
    _ = 2 ^ k * acceleratedOrbit m k + 2 ^ k * (3 ^ S * q) := by rw [hm]
    _ = 2 ^ k * (acceleratedOrbit m k + 3 ^ S * q) := by ring

/-- The same affine transport, stated as a nontrivial congruence modulo `3^S`. -/
theorem acceleratedOrbit_modEq_three_pow_of_affine {n m q k S C : ℕ}
    (hn : 2 ^ k * acceleratedOrbit n k = 3 ^ S * n + C)
    (hm : 2 ^ k * acceleratedOrbit m k = 3 ^ S * m + C)
    (hnm : n = m + 2 ^ k * q) :
    acceleratedOrbit n k ≡ acceleratedOrbit m k [MOD 3 ^ S] := by
  rw [acceleratedOrbit_eq_add_of_affine hn hm hnm]
  simp [Nat.ModEq, Nat.add_mul_mod_self_left]

/-- Decomposition into the canonical residue and its dyadic quotient. -/
theorem eq_mod_add_two_pow_mul_div (n k : ℕ) :
    n = n % 2 ^ k + 2 ^ k * (n / 2 ^ k) := by
  exact (Nat.mod_add_div n (2 ^ k)).symm

/-- Exact orbit transport from an arbitrary input to its canonical residue. -/
theorem acceleratedOrbit_eq_residue_add_of_affine {n k S C : ℕ}
    (hn : 2 ^ k * acceleratedOrbit n k = 3 ^ S * n + C)
    (hr : 2 ^ k * acceleratedOrbit (n % 2 ^ k) k =
      3 ^ S * (n % 2 ^ k) + C) :
    acceleratedOrbit n k = acceleratedOrbit (n % 2 ^ k) k +
      3 ^ S * (n / 2 ^ k) := by
  exact acceleratedOrbit_eq_add_of_affine hn hr (eq_mod_add_two_pow_mul_div n k)

/-- The meaningful MOD 256 affine-orbit identity, with explicit affine hypotheses. -/
theorem acceleratedOrbit8_eq_residue_add_of_affine {n S C : ℕ}
    (hn : 256 * acceleratedOrbit n 8 = 3 ^ S * n + C)
    (hr : 256 * acceleratedOrbit (n % 256) 8 = 3 ^ S * (n % 256) + C) :
    acceleratedOrbit n 8 = acceleratedOrbit (n % 256) 8 + 3 ^ S * (n / 256) := by
  apply acceleratedOrbit_eq_residue_add_of_affine (k := 8)
  · simpa using hn
  · simpa using hr

end CollatzResidueSieve256

end Assembly256.Compatibility

/-! Source component: `../m7/NumericalAudit.lean`; retained under an assembly namespace. -/

namespace Assembly256.Numerical

/-!
# Independent finite audit of the eight-step residue sieve

This file deliberately uses only structural recursion and ordinary `decide`.
It contains numerical certificates and counterexamples, not an unconditional
Collatz assertion. The general affine and modular-invariance theorems belong
to the algebraic component; finite affine checks here are not substituted for
those theorems.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace CollatzResidueSieve256Audit

/-- The accelerated Collatz map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Number of odd steps before time `k`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

/-- Exact additive correction in the accelerated affine identity. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if acceleratedOrbit n k % 2 = 0 then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

/-- The eight-step high-odd-density residue predicate. -/
abbrev Survives8 (r : ℕ) : Prop := 6 ≤ cycleOdds r 8

/-- Independently recomputed exceptional residues modulo 256. -/
def survivorResidues256 : List ℕ :=
  [27, 31, 41, 47, 54, 55, 62, 63, 71, 82, 83, 91, 103, 111,
    121, 126, 127, 137, 155, 159, 167, 169, 191, 206, 207, 222, 223,
    225, 231, 233, 235, 239, 251, 252, 253, 254, 255]

/-- Ordinary-kernel exact survivor-list certificate. -/
theorem survivor_list_certificate :
    (List.range 256).filter (fun r => decide (Survives8 r)) =
      survivorResidues256 := by
  decide

/-- The requested survivor count is correct. -/
theorem survivor_count : survivorResidues256.length = 37 := by
  decide

/-- Exact count of the complementary (good) classes. -/
theorem good_count :
    ((List.range 256).filter (fun r => decide (cycleOdds r 8 < 6))).length =
      219 := by
  decide

/-- The displayed survivor list has no repetitions. -/
theorem survivor_list_nodup : survivorResidues256.Nodup := by
  decide

/-- The coarse universal correction bound behind the requested cutoff 505. -/
theorem universal_correction_bound_certificate :
    (List.range 256).all (fun r => decide (cycleCorrection r 8 < 3 ^ 8)) =
      true := by
  decide

/-- On good classes, the power gap is at least 13. -/
theorem good_power_gap_certificate :
    (List.range 256).all (fun r => decide
      (cycleOdds r 8 < 6 → 13 ≤ 256 - 3 ^ cycleOdds r 8)) = true := by
  decide

/-- Exact sharp correction upper bound, separately for each odd count. -/
theorem correction_bound_by_odds_certificate :
    (List.range 256).all (fun r => decide
      (cycleCorrection r 8 ≤
        2 ^ (8 - cycleOdds r 8) *
          (3 ^ cycleOdds r 8 - 2 ^ cycleOdds r 8))) = true := by
  decide

/-- The extremal correction among good classes occurs at residue 248. -/
theorem sharp_good_correction_witness :
    cycleOdds 248 8 = 5 ∧ cycleCorrection 248 8 = 1688 ∧
      2 ^ (8 - 5) * (3 ^ 5 - 2 ^ 5) = 1688 := by
  decide

/-- Class-wise sufficient cutoff obtained from the exact correction table. -/
def classCutoff (r : ℕ) : ℕ :=
  if cycleOdds r 8 < 6 then
    cycleCorrection r 8 / (256 - 3 ^ cycleOdds r 8) + 1
  else 0

/-- The maximum class-wise cutoff is 130, not 505. -/
theorem maximum_classCutoff :
    (List.range 256).foldr (fun r m => max (classCutoff r) m) 0 = 130 := by
  decide

/-- The coarse and sharp arithmetic cutoffs, exactly as natural numbers. -/
theorem cutoff_arithmetic :
    3 ^ 8 / 13 + 1 = 505 ∧ 1688 / 13 + 1 = 130 := by
  decide

/-- All good-class non-descents below the sharp sufficient cutoff 130. -/
theorem finite_nonDescent_certificate :
    (List.range 130).filter (fun n => decide
      (¬ Survives8 (n % 256) ∧ ¬ acceleratedOrbit n 8 < n)) =
      [0, 1, 2, 7, 9, 18, 19, 25] := by
  decide

/-- The largest good-class non-descent is 25, which grows to 26. -/
theorem sharp_cutoff_counterexample :
    ¬ Survives8 (25 % 256) ∧ acceleratedOrbit 25 8 = 26 := by
  decide

/-- Eight-step parity at time three is not the third input bit. -/
theorem lsb_shortcut_counterexample :
    acceleratedOrbit 2 3 % 2 = 1 ∧ Nat.testBit 2 3 = false := by
  decide

/-- Modulus 128 does not determine an eight-step odd count. -/
theorem modulus_128_insufficient :
    0 % 128 = 128 % 128 ∧ cycleOdds 0 8 = 0 ∧ cycleOdds 128 8 = 1 := by
  decide

/-- Not every large residue class has eight-step numerical descent. -/
theorem survivor_growth_counterexample :
    Survives8 255 ∧ acceleratedOrbit 255 8 = 6560 := by
  decide

/-- Numerical descent at the requested cutoff need not drop binary size. -/
theorem value_descent_does_not_imply_size_descent :
    505 ≤ 505 ∧ ¬ Survives8 (505 % 256) ∧
      acceleratedOrbit 505 8 = 481 ∧ 481 < 505 ∧
      Nat.size (acceleratedOrbit 505 8) = Nat.size 505 := by
  decide

/-- An orbit with eight-step descent can contain a size-increasing first step. -/
theorem descent_orbit_with_initial_growth :
    acceleratedStep 505 = 758 ∧ Nat.size 505 < Nat.size 758 ∧
      acceleratedOrbit 505 8 < 505 := by
  decide

/-- Even a small eight-step descent need not be descent at every step. -/
theorem nonmonotone_descent_counterexample :
    acceleratedOrbit 3 8 = 2 ∧ 3 < acceleratedStep 3 := by
  decide

/-- Finite cross-check of parity/correction invariance and the exact affine
change under `n ↦ n + 256*q`; this is data for the independent audit only. -/
theorem finite_affine_invariance_audit :
    (List.range 256).all (fun r => (List.range 11).all (fun q => decide
      (cycleOdds (r + 256 * q) 8 = cycleOdds r 8 ∧
        cycleCorrection (r + 256 * q) 8 = cycleCorrection r 8 ∧
        acceleratedOrbit (r + 256 * q) 8 =
          acceleratedOrbit r 8 + 3 ^ cycleOdds r 8 * q))) = true := by
  decide


/-- First numerical-descent times for every `n` with `3 ≤ n < 505`.
The entry at index `i` belongs to `n = i + 3`. -/
def smallDescentWitnesses : List ℕ :=
[
    4, 1, 2, 1, 7, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 59, 1, 2, 1, 56, 1, 2, 1,
    4, 1, 2, 1, 8, 1, 2, 1, 5, 1, 2, 1, 54, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1, 54, 1, 2, 1,
    4, 1, 2, 1, 51, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 45, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 42, 1, 2, 1, 5, 1, 2, 1, 31, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1, 15, 1, 2, 1,
    4, 1, 2, 1, 7, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 40, 1, 2, 1, 21, 1, 2, 1,
    4, 1, 2, 1, 29, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1, 13, 1, 2, 1,
    4, 1, 2, 1, 8, 1, 2, 1, 5, 1, 2, 1, 13, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1, 31, 1, 2, 1,
    4, 1, 2, 1, 12, 1, 2, 1, 5, 1, 2, 1, 20, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 27, 1, 2, 1, 13, 1, 2, 1,
    4, 1, 2, 1, 7, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 24, 1, 2, 1, 10, 1, 2, 1,
    4, 1, 2, 1, 8, 1, 2, 1, 5, 1, 2, 1, 13, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1, 21, 1, 2, 1,
    4, 1, 2, 1, 21, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 10, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 16, 1, 2, 1, 5, 1, 2, 1, 10, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1, 12, 1, 2, 1,
    4, 1, 2, 1, 7, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 15, 1, 2, 1, 15, 1, 2, 1,
    4, 1, 2, 1, 10, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1, 40, 1, 2, 1,
    4, 1, 2, 1, 8, 1, 2, 1, 5, 1, 2, 1, 12, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1, 16, 1, 2, 1,
    4, 1, 2, 1, 20, 1, 2, 1, 5, 1, 2, 1, 27, 1, 2, 1,
    4, 1, 2, 1, 5, 1,
  ]

/-- Look up the small-input witness with a total fallback. -/
def smallDescentWitness (i : Fin 502) : ℕ :=
  smallDescentWitnesses.getD i.val 1

/-- Ordinary-kernel verification of all 502 small-input witnesses. -/
theorem small_descent_certificate : ∀ i : Fin 502,
    1 ≤ smallDescentWitness i ∧ smallDescentWitness i ≤ 59 ∧
      acceleratedOrbit (i.val + 3) (smallDescentWitness i) < i.val + 3 := by
  decide

/-- [C] Every input below the coarse cutoff has a positive-time numerical
(or binary-size) descent.  This is a proved finite statement, not a residual
Collatz hypothesis. -/
theorem exists_size_or_value_descent_of_small {n : ℕ}
    (hn : 3 ≤ n) (hN : n < 505) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 59 ∧
      (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
        acceleratedOrbit n k < n) := by
  let i : Fin 502 := ⟨n - 3, by omega⟩
  obtain ⟨hk, hk59, hdesc⟩ := small_descent_certificate i
  have hi : i.val + 3 = n := by
    dsimp [i]
    omega
  rw [hi] at hdesc
  exact ⟨smallDescentWitness i, hk, hk59, Or.inr hdesc⟩

/-- The worst small witness is time 59 at input 27. -/
theorem worst_small_descent_witness :
    smallDescentWitness ⟨24, by decide⟩ = 59 ∧
      acceleratedOrbit 27 59 = 23 := by
  decide


end CollatzResidueSieve256Audit

end Assembly256.Numerical

/-! Source component: `../m7/Countermodels.lean`; retained under an assembly namespace. -/

namespace Assembly256.Models

/-!
# Countermodels for overstrong residue-cage formulations

The model in this file is abstract.  It demonstrates a logical gap, not a
counterexample to the Collatz conjecture: later good blocks and local descent
at those blocks do not imply descent from the original point without an
additional non-growth or cumulative-descent hypothesis.
-/

set_option warningAsError true

namespace CollatzResidueSieve256Audit.Countermodels

/-- A two-point oscillation inside `Nat.size = 3`. -/
def oscillate (n : ℕ) : ℕ := if n = 4 then 5 else if n = 5 then 4 else n

/-- The unique good block value in the model. -/
abbrev Good (n : ℕ) : Prop := n = 5

/-- The good value has exactly the local numerical descent supplied by a
finite residue sieve. -/
theorem local_descent_at_good {n : ℕ} (hn : Good n) : oscillate n < n := by
  unfold Good at hn
  subst n
  decide

/-- Starting at either oscillating value, a good block occurs at a positive
time at most two. -/
theorem bounded_good_event {n : ℕ} (hn : n = 4 ∨ n = 5) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ Good (oscillate^[k] n) := by
  rcases hn with rfl | rfl
  · exact ⟨1, by decide, by decide, rfl⟩
  · exact ⟨2, by decide, by decide, by decide⟩

/-- Exact iterates from four: even times give four and odd times give five. -/
theorem oscillate_iterate_four (k : ℕ) :
    oscillate^[k] 4 = if k % 2 = 0 then 4 else 5 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 = 1 := by omega
        simp [hk, hk1, oscillate]
      · have hk0 : k % 2 = 1 := by omega
        have hk1 : (k + 1) % 2 = 0 := by omega
        simp [hk0, hk1, oscillate]

/-- Every iterate from four stays in the original binary-size band. -/
theorem oscillate_same_size (k : ℕ) :
    Nat.size (oscillate^[k] 4) = Nat.size 4 := by
  rw [oscillate_iterate_four]
  by_cases hk : k % 2 = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    decide

/-- Nevertheless, no positive iterate from four has either branch of the
canonical Level-8 size-or-value descent. -/
theorem no_size_or_value_descent_from_four :
    ¬ ∃ k : ℕ, 1 ≤ k ∧
      (Nat.size (oscillate^[k] 4) < Nat.size 4 ∨ oscillate^[k] 4 < 4) := by
  rintro ⟨k, _hk, hsize | hvalue⟩
  · rw [oscillate_same_size k] at hsize
    exact Nat.lt_irrefl _ hsize
  · rw [oscillate_iterate_four] at hvalue
    by_cases hk : k % 2 = 0 <;> simp [hk] at hvalue

/-- The conjunction packages the precise failed inference. -/
theorem good_blocks_without_carry :
    (∀ n : ℕ, n = 4 ∨ n = 5 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ Good (oscillate^[k] n)) ∧
    (∀ n : ℕ, Good n → oscillate n < n) ∧
    (∀ k : ℕ, Nat.size (oscillate^[k] 4) = Nat.size 4) ∧
    ¬ ∃ k : ℕ, 1 ≤ k ∧
      (Nat.size (oscillate^[k] 4) < Nat.size 4 ∨ oscillate^[k] 4 < 4) := by
  exact ⟨fun _ hn => bounded_good_event hn, fun _ hn => local_descent_at_good hn,
    oscillate_same_size, no_size_or_value_descent_from_four⟩


end CollatzResidueSieve256Audit.Countermodels

end Assembly256.Models

/-! Source component: `Integration.lean`; retained under an assembly namespace. -/

namespace Assembly256.Integration

/-!
# Level 9 integration interface

This component fixes the autonomous base map and the exact Level-8 boundary.
It contains no finite-sieve assertion and no open residual input is inhabited.
The final implications are conditional: an assumption marked `[H]` is a theorem
parameter, while the accelerated Collatz statement marked `[C]` is never proved
without such a parameter.
-/

set_option warningAsError true

namespace CollatzResidueSieve256

/-- The Terras accelerated map, using the parity predicate from the brief. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

/-- Peel a step off the end of an orbit. -/
theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Peel a step off the beginning of an orbit. -/
theorem acceleratedOrbit_succ' (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

/-- Concatenation of accelerated orbit intervals. -/
theorem acceleratedOrbit_add (n m k : ℕ) :
    acceleratedOrbit n (m + k) = acceleratedOrbit (acceleratedOrbit n m) k := by
  simpa [acceleratedOrbit, Nat.add_comm] using
    (Function.iterate_add_apply acceleratedStep k m n)

/-- The modulo-two presentation is equivalent to the `Even` definition. -/
theorem acceleratedStep_eq_mod (n : ℕ) :
    acceleratedStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  simp only [acceleratedStep, Nat.even_iff]

/-- Positive inputs remain positive under one accelerated step. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  rw [acceleratedStep_eq_mod]
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

/-- Positive inputs remain positive throughout the accelerated orbit. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [show k + 1 = k + 1 by rfl, acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- A smaller binary size forces a smaller natural value. -/
theorem lt_of_size_lt {x n : ℕ} (h : Nat.size x < Nat.size n) : x < n := by
  by_contra hnot
  have hnx : n ≤ x := by omega
  exact (Nat.not_le_of_gt h) (Nat.size_le_size hnx)

/-- [C] Positive-time numerical descent for a deterministic natural map. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- [H] Canonical Level-8 carry/overflow non-persistence. The first branch is
strict binary-size descent and the second is strict numerical descent. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
      acceleratedOrbit n k < n)

/-- [H] The size-only strengthening of the canonical disjunction. It is proved
below to be equivalent to `CarryOverflowNonPersistence`, not assumed so. -/
def SizeDescentNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    Nat.size (acceleratedOrbit n k) < Nat.size n

/-- [C] Arrival at one for every positive accelerated orbit. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, acceleratedOrbit n k = 1

/-- Carry non-persistence gives positive-time numerical descent. -/
theorem strictDescent_of_carryOverflowNonPersistence
    (hcarry : CarryOverflowNonPersistence) : StrictDescent acceleratedStep := by
  intro n hn
  by_cases hn2 : n = 2
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    norm_num [acceleratedOrbit, acceleratedStep, Nat.even_iff]
  · obtain ⟨k, hk, hsize | hvalue⟩ := hcarry n (by omega)
    · exact ⟨k, by omega, lt_of_size_lt hsize⟩
    · exact ⟨k, by omega, hvalue⟩

/-- Positivity is inherited by iteration of a positivity-preserving map. -/
theorem iterate_pos {T : ℕ → ℕ} (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hpos _ ih

/-- Positive-time strict descent for a positivity-preserving map gives arrival
at one by strong induction on the current natural value. -/
theorem reachesOne_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n) (hdesc : StrictDescent T) :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, T^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      obtain ⟨k, _hk, hk⟩ := hdesc n (by omega)
      have hkpos : 0 < T^[k] n := iterate_pos hpos hn k
      obtain ⟨l, hl⟩ := ih (T^[k] n) hk hkpos
      refine ⟨l + k, ?_⟩
      rw [Function.iterate_add_apply, hl]

/-- [C] Conditional accelerated Collatz convergence from `[H]` carry
non-persistence. No instance of the hypothesis is constructed here. -/
theorem acceleratedCollatz_of_carryOverflowNonPersistence
    (hcarry : CarryOverflowNonPersistence) : AcceleratedCollatzConjecture := by
  intro n hn
  exact reachesOne_of_strictDescent acceleratedStep
    (fun _ hm => acceleratedStep_pos hm)
    (strictDescent_of_carryOverflowNonPersistence hcarry) n (by omega)

/-- Conversely, accelerated convergence supplies the numerical branch of the
canonical carry statement with a positive witness. -/
theorem carryOverflowNonPersistence_of_acceleratedCollatz
    (hconv : AcceleratedCollatzConjecture) : CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨k, hk⟩ := hconv n (by omega)
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  exact ⟨k, hkpos, Or.inr (by rw [hk]; omega)⟩

/-- The exact logical strength of the canonical Level-8 boundary. -/
theorem carryOverflowNonPersistence_iff_acceleratedCollatz :
    CarryOverflowNonPersistence ↔ AcceleratedCollatzConjecture :=
  ⟨acceleratedCollatz_of_carryOverflowNonPersistence,
    carryOverflowNonPersistence_of_acceleratedCollatz⟩

/-- The numerical alternative in Carry can be followed by induction until a
strict size drop occurs. Individual intermediate steps may increase in size. -/
theorem sizeDescentNonPersistence_of_carryOverflowNonPersistence
    (hcarry : CarryOverflowNonPersistence) : SizeDescentNonPersistence := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      obtain ⟨k, hk, hsize | hvalue⟩ := hcarry n hn
      · exact ⟨k, hk, hsize⟩
      · have hxpos : 0 < acceleratedOrbit n k :=
          acceleratedOrbit_pos (by omega) k
        by_cases hx : 3 ≤ acceleratedOrbit n k
        · obtain ⟨j, hj, hjdesc⟩ := ih _ hvalue hx
          refine ⟨k + j, by omega, ?_⟩
          rw [acceleratedOrbit_add]
          exact hjdesc.trans_le (Nat.size_le_size (Nat.le_of_lt hvalue))
        · by_cases hx1 : acceleratedOrbit n k = 1
          · refine ⟨k, hk, ?_⟩
            rw [hx1, Nat.size_one]
            exact Nat.lt_size.mpr (by norm_num; omega)
          · have hx2 : acceleratedOrbit n k = 2 := by omega
            by_cases hn4 : 4 ≤ n
            · refine ⟨k, hk, ?_⟩
              rw [hx2]
              have htwo : Nat.size 2 = 2 := by decide
              rw [htwo]
              exact Nat.lt_size.mpr (by norm_num; exact hn4)
            · have hn3 : n = 3 := by omega
              subst n
              refine ⟨k + 1, by omega, ?_⟩
              rw [acceleratedOrbit_succ, hx2]
              decide

/-- A size-only witness is immediately a canonical carry witness. -/
theorem carryOverflowNonPersistence_of_sizeDescentNonPersistence
    (hsize : SizeDescentNonPersistence) : CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨k, hk, hdesc⟩ := hsize n hn
  exact ⟨k, hk, Or.inl hdesc⟩

/-- The size-only and size-or-value formulations are equivalent. -/
theorem sizeDescentNonPersistence_iff_carryOverflowNonPersistence :
    SizeDescentNonPersistence ↔ CarryOverflowNonPersistence :=
  ⟨carryOverflowNonPersistence_of_sizeDescentNonPersistence,
    sizeDescentNonPersistence_of_carryOverflowNonPersistence⟩

/-- [C] Conditional accelerated convergence from the size-only formulation. -/
theorem acceleratedCollatz_of_sizeDescentNonPersistence
    (hsize : SizeDescentNonPersistence) : AcceleratedCollatzConjecture :=
  acceleratedCollatz_of_carryOverflowNonPersistence
    (carryOverflowNonPersistence_of_sizeDescentNonPersistence hsize)

end CollatzResidueSieve256

end Assembly256.Integration

/-!
# Canonical Level 9 API

The assembly namespaces above preserve the independently audited components.
This namespace exposes their common definitions and proves the bridges between
the forward affine recursions and the finite threshold/table implementations.
`[H]` marks the sole open residual mathematical input. `[C]` marks conditional
conclusions; no unconditional Collatz assertion is made.
-/

namespace CollatzResidueSieve256

/-- The accelerated Collatz map. -/
abbrev acceleratedStep (n : ℕ) : ℕ :=
  Assembly256.Conditional.CollatzResidueSieve256.acceleratedStep n

/-- The accelerated orbit, based at time zero. -/
abbrev acceleratedOrbit (n k : ℕ) : ℕ :=
  Assembly256.Conditional.CollatzResidueSieve256.acceleratedOrbit n k

/-- Number of odd states in the first `k` accelerated steps. -/
abbrev cycleOdds (n k : ℕ) : ℕ :=
  Assembly256.Conditional.CollatzResidueSieve256.orbitOdds n k

/-- The exact additive affine correction. -/
abbrev cycleCorrection (n k : ℕ) : ℕ :=
  Assembly256.Conditional.CollatzResidueSieve256.affineCorrection n k

/-- The length-`k` parity word, with `true` denoting an odd state. -/
abbrev parityWord (n k : ℕ) : Fin k → Bool :=
  Assembly256.Affine.Collatz.ResidueSieve256.parityWord n k

/-- A residue survives the eight-step sieve iff its word has at least six odds. -/
abbrev Survives8 (r : ℕ) : Prop :=
  Assembly256.Conditional.CollatzResidueSieve256.Survives8 r

/-- The exact subtraction-form critical-descent predicate. -/
abbrev CriticalDescentAt (n k : ℕ) : Prop :=
  Assembly256.Conditional.CollatzResidueSieve256.CriticalDescentAt n k

/-- [H] The open survivor-class positive-time critical-descent assertion. -/
abbrev HighOddDensityResidue256Conjecture : Prop :=
  Assembly256.Conditional.CollatzResidueSieve256.HighOddDensityResidue256Conjecture

/-- [H] A separately bounded-gap strengthening of the residual assertion. -/
abbrev BoundedHighOddDensityResidue256Conjecture (W : ℕ) : Prop :=
  Assembly256.Conditional.CollatzResidueSieve256.BoundedHighOddDensityResidue256Conjecture W

/-- [H] Canonical Level-8 size-or-value carry non-persistence. -/
abbrev CarryOverflowNonPersistence : Prop :=
  Assembly256.Conditional.CollatzResidueSieve256.CarryOverflowNonPersistence

/-- [H] The equivalent size-only formulation of carry non-persistence. -/
abbrev SizeDescentNonPersistence : Prop :=
  Assembly256.Integration.CollatzResidueSieve256.SizeDescentNonPersistence

/-- [C] Accelerated Collatz convergence, used only as a conditional conclusion. -/
abbrev AcceleratedCollatzConjecture : Prop :=
  Assembly256.Conditional.CollatzResidueSieve256.AcceleratedCollatzConjecture

/-- The finite certificate which is proved below, not left as an open input. -/
abbrev EightStepDescentCertificate : Prop :=
  Assembly256.Conditional.CollatzResidueSieve256.EightStepDescentCertificate

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

@[simp] theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) :=
  Assembly256.Conditional.CollatzResidueSieve256.acceleratedOrbit_succ n k

theorem acceleratedOrbit_succ' (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k :=
  Assembly256.Integration.CollatzResidueSieve256.acceleratedOrbit_succ' n k

theorem acceleratedOrbit_add (n j k : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit (acceleratedOrbit n j) k :=
  Assembly256.Conditional.CollatzResidueSieve256.acceleratedOrbit_add n j k

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

theorem cycleOdds_succ (n k : ℕ) :
    cycleOdds n (k + 1) = cycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0 :=
  Assembly256.Conditional.CollatzResidueSieve256.orbitOdds_succ n k

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleCorrection_succ (n k : ℕ) :
    cycleCorrection n (k + 1) =
      if Odd (acceleratedOrbit n k) then 3 * cycleCorrection n k + 2 ^ k
      else cycleCorrection n k :=
  Assembly256.Conditional.CollatzResidueSieve256.affineCorrection_succ n k

/-- The exact affine identity `2^k*T^k(n)=3^S*n+C`. -/
theorem affine_identity (n k : ℕ) :
    2 ^ k * acceleratedOrbit n k = 3 ^ cycleOdds n k * n + cycleCorrection n k :=
  Assembly256.Conditional.CollatzResidueSieve256.affine_identity n k

/-- The meaningful affine congruence modulo `2^k`, not merely modulo `2^0`. -/
theorem affine_numerator_modEq (n k : ℕ) :
    3 ^ cycleOdds n k * n + cycleCorrection n k ≡ 0 [MOD 2 ^ k] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  exact ⟨acceleratedOrbit n k, (affine_identity n k).symm⟩

/-- The critical inequality is equivalent to actual strict numerical descent. -/
theorem criticalDescentAt_iff_orbit_lt (n k : ℕ) :
    CriticalDescentAt n k ↔ acceleratedOrbit n k < n :=
  Assembly256.Conditional.CollatzResidueSieve256.criticalDescentAt_iff_orbit_lt n k

/-- The strict-descent criterion in its direct two-hypothesis form. -/
theorem acceleratedOrbit_lt_of_descent_test {n k : ℕ}
    (hpow : 3 ^ cycleOdds n k < 2 ^ k)
    (hcorrection : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n) :
    acceleratedOrbit n k < n :=
  (criticalDescentAt_iff_orbit_lt n k).mp ⟨hpow, hcorrection⟩

private theorem cycleOdds_eq_affine (n k : ℕ) :
    cycleOdds n k =
      Assembly256.Affine.Collatz.ResidueSieve256.cycleOdds n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · have ho : ¬ Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr h
        have hA : Even (Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit n k) := by exact h
        simp [cycleOdds,
          Assembly256.Affine.Collatz.ResidueSieve256.cycleOdds,
          Assembly256.Affine.Collatz.ResidueSieve256.affineState_succ,
          Assembly256.Conditional.CollatzResidueSieve256.orbitOdds_succ,
          hA, ho, ih]
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        have hA : ¬ Even (Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit n k) := by exact h
        simp [cycleOdds,
          Assembly256.Affine.Collatz.ResidueSieve256.cycleOdds,
          Assembly256.Affine.Collatz.ResidueSieve256.affineState_succ,
          Assembly256.Conditional.CollatzResidueSieve256.orbitOdds_succ,
          hA, ho, ih]

private theorem cycleCorrection_eq_affine (n k : ℕ) :
    cycleCorrection n k =
      Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · have ho : ¬ Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr h
        have hA : Even (Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit n k) := by exact h
        simp [cycleCorrection,
          Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection,
          Assembly256.Affine.Collatz.ResidueSieve256.affineState_succ,
          Assembly256.Conditional.CollatzResidueSieve256.affineCorrection_succ,
          hA, ho, ih]
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        have hA : ¬ Even (Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit n k) := by exact h
        simp [cycleCorrection,
          Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection,
          Assembly256.Affine.Collatz.ResidueSieve256.affineState_succ,
          Assembly256.Conditional.CollatzResidueSieve256.affineCorrection_succ,
          hA, ho, ih]

/-- Odd counts are invariant on each full residue class modulo `2^k`. -/
theorem cycleOdds_eq_of_modEq {n r k : ℕ} (h : n ≡ r [MOD 2 ^ k]) :
    cycleOdds n k = cycleOdds r k := by
  rw [cycleOdds_eq_affine, cycleOdds_eq_affine]
  exact Assembly256.Affine.Collatz.ResidueSieve256.cycleOdds_eq_of_modEq h

/-- Corrections are invariant on each full residue class modulo `2^k`. -/
theorem cycleCorrection_eq_of_modEq {n r k : ℕ} (h : n ≡ r [MOD 2 ^ k]) :
    cycleCorrection n k = cycleCorrection r k := by
  rw [cycleCorrection_eq_affine, cycleCorrection_eq_affine]
  exact Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection_eq_of_modEq h

/-- The complete parity word is invariant on a residue class modulo `2^k`. -/
theorem parityWord_eq_of_modEq {n r k : ℕ} (h : n ≡ r [MOD 2 ^ k]) :
    parityWord n k = parityWord r k :=
  Assembly256.Affine.Collatz.ResidueSieve256.parityWord_eq_of_modEq h

/-- After `j` steps, a modulus `2^k` retains exactly `k-j` certified bits. -/
theorem acceleratedOrbit_modEq_of_modEq {n r : ℕ} {j k : ℕ}
    (hjk : j ≤ k) (h : n ≡ r [MOD 2 ^ k]) :
    acceleratedOrbit n j ≡ acceleratedOrbit r j [MOD 2 ^ (k - j)] :=
  Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_modEq_of_modEq hjk h

/-- The sharp subtraction-form correction bound. -/
theorem cycleCorrection_le_sharp (n k : ℕ) :
    cycleCorrection n k ≤
      2 ^ (k - cycleOdds n k) * (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) := by
  rw [cycleCorrection_eq_affine, cycleOdds_eq_affine]
  exact Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection_le_sharp n k

/-- The sharp uniform correction-ratio cutoff for all words with at most five odds. -/
theorem acceleratedOrbit_lt_eight_of_odd_count_le_five_130 {n : ℕ}
    (hodds : cycleOdds n 8 ≤ 5) (hn : 130 ≤ n) : acceleratedOrbit n 8 < n := by
  apply Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit_lt_eight_of_odd_count_le_five_130
    (hn := hn)
  rw [← cycleOdds_eq_affine]
  exact hodds

/-- The requested coarse cutoff 505 is sufficient for the same good words. -/
theorem acceleratedOrbit_lt_eight_of_odd_count_le_five_505 {n : ℕ}
    (hodds : cycleOdds n 8 ≤ 5) (hn : 505 ≤ n) : acceleratedOrbit n 8 < n :=
  acceleratedOrbit_lt_eight_of_odd_count_le_five_130 hodds (by omega)

/-- `Survives8` is exactly a property of the residue modulo 256. -/
theorem survives8_iff_mod256 (n : ℕ) : Survives8 n ↔ Survives8 (n % 256) := by
  change 6 ≤ cycleOdds n 8 ↔ 6 ≤ cycleOdds (n % 256) 8
  rw [cycleOdds_eq_of_modEq (Nat.mod_modEq n 256).symm]

/-- Unconditional exact transport from a canonical dyadic residue to its fiber. -/
theorem acceleratedOrbit_eq_residue_add (n k : ℕ) :
    acceleratedOrbit n k = acceleratedOrbit (n % 2 ^ k) k +
      3 ^ cycleOdds n k * (n / 2 ^ k) := by
  have hnm : n ≡ n % 2 ^ k [MOD 2 ^ k] := (Nat.mod_modEq n (2 ^ k)).symm
  have hS : cycleOdds n k = cycleOdds (n % 2 ^ k) k :=
    cycleOdds_eq_of_modEq hnm
  have hC : cycleCorrection n k = cycleCorrection (n % 2 ^ k) k :=
    cycleCorrection_eq_of_modEq hnm
  have hn := affine_identity n k
  have hr := affine_identity (n % 2 ^ k) k
  rw [← hS, ← hC] at hr
  have hdecomp : n = n % 2 ^ k + 2 ^ k * (n / 2 ^ k) :=
    (Nat.mod_add_div n (2 ^ k)).symm
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) k)
  calc
    2 ^ k * acceleratedOrbit n k = 3 ^ cycleOdds n k * n + cycleCorrection n k := hn
    _ = 3 ^ cycleOdds n k * (n % 2 ^ k + 2 ^ k * (n / 2 ^ k)) +
        cycleCorrection n k := by rw [← hdecomp]
    _ = (3 ^ cycleOdds n k * (n % 2 ^ k) + cycleCorrection n k) +
        2 ^ k * (3 ^ cycleOdds n k * (n / 2 ^ k)) := by ring
    _ = 2 ^ k * acceleratedOrbit (n % 2 ^ k) k +
        2 ^ k * (3 ^ cycleOdds n k * (n / 2 ^ k)) := by rw [hr]
    _ = 2 ^ k * (acceleratedOrbit (n % 2 ^ k) k +
        3 ^ cycleOdds n k * (n / 2 ^ k)) := by ring

/-- The exact transport identity specialized to the 256-residue sieve. -/
theorem acceleratedOrbit8_eq_residue_add_256 (n : ℕ) :
    acceleratedOrbit n 8 = acceleratedOrbit (n % 256) 8 +
      3 ^ cycleOdds n 8 * (n / 256) := by
  simpa using acceleratedOrbit_eq_residue_add n 8

private theorem threshold_cycleOdds_eq_affine (n k : ℕ) :
    Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleOdds n k =
      Assembly256.Affine.Collatz.ResidueSieve256.cycleOdds n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · have hT : Even (Assembly256.Threshold.Collatz.Level9.ResidueSieve256.acceleratedOrbit n k) := by exact h
        have hA : Even (Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit n k) := by exact h
        simp [Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleOdds,
          Assembly256.Affine.Collatz.ResidueSieve256.cycleOdds,
          Assembly256.Affine.Collatz.ResidueSieve256.affineState_succ, hT, hA, ih]
      · have hT : ¬ Even (Assembly256.Threshold.Collatz.Level9.ResidueSieve256.acceleratedOrbit n k) := by exact h
        have hA : ¬ Even (Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit n k) := by exact h
        simp [Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleOdds,
          Assembly256.Affine.Collatz.ResidueSieve256.cycleOdds,
          Assembly256.Affine.Collatz.ResidueSieve256.affineState_succ, hT, hA, ih]

private theorem threshold_cycleCorrection_eq_affine (n k : ℕ) :
    Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleCorrection n k =
      Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · have hT : Even (Assembly256.Threshold.Collatz.Level9.ResidueSieve256.acceleratedOrbit n k) := by exact h
        have hA : Even (Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit n k) := by exact h
        simp [Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleCorrection,
          Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection,
          Assembly256.Affine.Collatz.ResidueSieve256.affineState_succ, hT, hA, ih]
      · have hT : ¬ Even (Assembly256.Threshold.Collatz.Level9.ResidueSieve256.acceleratedOrbit n k) := by exact h
        have hA : ¬ Even (Assembly256.Affine.Collatz.ResidueSieve256.acceleratedOrbit n k) := by exact h
        simp [Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleCorrection,
          Assembly256.Affine.Collatz.ResidueSieve256.affineCorrection,
          Assembly256.Affine.Collatz.ResidueSieve256.affineState_succ, hT, hA, ih]

private theorem cycleOdds_eq_threshold (n k : ℕ) :
    cycleOdds n k =
      Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleOdds n k :=
  (cycleOdds_eq_affine n k).trans (threshold_cycleOdds_eq_affine n k).symm

private theorem cycleCorrection_eq_threshold (n k : ℕ) :
    cycleCorrection n k =
      Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleCorrection n k :=
  (cycleCorrection_eq_affine n k).trans (threshold_cycleCorrection_eq_affine n k).symm

private theorem threshold_survives8_iff (r : ℕ) :
    Assembly256.Threshold.Collatz.Level9.ResidueSieve256.Survives8 r ↔ Survives8 r := by
  change 6 ≤ Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleOdds r 8 ↔
    6 ≤ cycleOdds r 8
  rw [cycleOdds_eq_threshold]

private theorem thresholdAffine (n : ℕ) :
    256 * Assembly256.Threshold.Collatz.Level9.ResidueSieve256.acceleratedOrbit n 8 =
      3 ^ Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleOdds (n % 256) 8 * n +
        Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleCorrection (n % 256) 8 := by
  have h := affine_identity n 8
  have hpow : 2 ^ 8 = 256 := by decide
  rw [hpow] at h
  have hodds : cycleOdds n 8 =
      Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleOdds (n % 256) 8 := by
    rw [cycleOdds_eq_of_modEq (Nat.mod_modEq n 256).symm, cycleOdds_eq_threshold]
  have hcorr : cycleCorrection n 8 =
      Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleCorrection (n % 256) 8 := by
    rw [cycleCorrection_eq_of_modEq (Nat.mod_modEq n 256).symm,
      cycleCorrection_eq_threshold]
  rw [hodds, hcorr] at h
  exact h

/-- Exact correction-ratio bound on all 219 good residue classes. -/
theorem correctionRatioBound : ∀ r : Fin 256, cycleOdds r 8 < 6 →
    13 * cycleCorrection r 8 ≤ 1688 * (256 - 3 ^ cycleOdds r 8) := by
  intro r hr
  have hrT : Assembly256.Threshold.Collatz.Level9.ResidueSieve256.cycleOdds r 8 < 6 := by
    rw [← cycleOdds_eq_threshold]
    exact hr
  have h := Assembly256.Threshold.Collatz.Level9.ResidueSieve256.correctionRatioBound r hrT
  rw [cycleCorrection_eq_threshold, cycleOdds_eq_threshold]
  exact h

/-- The correction-ratio bound is attained at residue 248. -/
theorem correctionRatioBound_attained :
    cycleOdds 248 8 = 5 ∧ cycleCorrection 248 8 = 1688 := by
  decide

/-- Sharp reduction: above 25, non-descent at time eight forces a survivor. -/
theorem survives8_of_not_descent {n : ℕ} (hn : 26 ≤ n)
    (hnon : n ≤ acceleratedOrbit n 8) : Survives8 (n % 256) :=
  (threshold_survives8_iff _).mp
    (Assembly256.Threshold.Collatz.Level9.ResidueSieve256.survives8_of_not_descent
      thresholdAffine hn hnon)

/-- The requested threshold 505 is valid, though not sharp. -/
theorem survives8_of_not_descent_505 {n : ℕ} (hn : 505 ≤ n)
    (hnon : n ≤ acceleratedOrbit n 8) : Survives8 (n % 256) :=
  survives8_of_not_descent (by omega) hnon

/-- The sharp cutoff cannot be reduced: 25 is good and grows to 26 at time 8. -/
theorem counterexample_25 : acceleratedOrbit 25 8 = 26 ∧ ¬ Survives8 (25 % 256) := by
  refine ⟨by decide, ?_⟩
  change ¬ 6 ≤ Assembly256.Conditional.CollatzResidueSieve256.orbitOdds 25 8
  decide

/-- Surviving parity words never have numerical descent at time eight. -/
theorem not_descent_of_survives8 {n : ℕ} (hs : Survives8 (n % 256)) :
    n ≤ acceleratedOrbit n 8 :=
  Assembly256.Threshold.Collatz.Level9.ResidueSieve256.not_descent_of_survives8
    thresholdAffine ((threshold_survives8_iff _).mpr hs)

/-- Exact non-descent characterization, including all eight small exceptions. -/
theorem not_descent_iff_survives_or_exception {n : ℕ} : n ≤ acceleratedOrbit n 8 ↔
    Survives8 (n % 256) ∨
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 7 ∨ n = 9 ∨ n = 18 ∨ n = 19 ∨ n = 25 := by
  have h :=
    Assembly256.Threshold.Collatz.Level9.ResidueSieve256.not_descent_iff_survives_or_exception
      thresholdAffine (n := n)
  exact h.trans (or_congr (threshold_survives8_iff _) Iff.rfl)

/-- The finite eight-step interface is discharged by the sharp threshold theorem. -/
theorem eightStepDescentCertificate : EightStepDescentCertificate := by
  intro n hn hs
  refine ⟨8, by omega, le_rfl, ?_⟩
  by_contra hnot
  exact hs (survives8_of_not_descent_505 hn (Nat.le_of_not_gt hnot))

/-- [C] The residual hypothesis implies canonical carry non-persistence. -/
theorem carryOverflowNonPersistence_of_highOddDensity
    (hH : HighOddDensityResidue256Conjecture) : CarryOverflowNonPersistence :=
  Assembly256.Conditional.CollatzResidueSieve256.carryOverflowNonPersistence_of_highOddDensity
    eightStepDescentCertificate hH

/-- [C] The sole open residual hypothesis implies accelerated convergence. -/
theorem acceleratedCollatz_of_highOddDensity
    (hH : HighOddDensityResidue256Conjecture) : AcceleratedCollatzConjecture :=
  Assembly256.Conditional.CollatzResidueSieve256.acceleratedCollatz_of_highOddDensity
    eightStepDescentCertificate hH

/-- [C] Conversely, convergence supplies the residual survivor-class descent. -/
theorem highOddDensity_of_acceleratedCollatz
    (hconv : AcceleratedCollatzConjecture) : HighOddDensityResidue256Conjecture :=
  Assembly256.Conditional.CollatzResidueSieve256.highOddDensity_of_acceleratedCollatz hconv

/-- The residual is exactly as strong as accelerated Collatz convergence. -/
theorem highOddDensity_iff_acceleratedCollatz :
    HighOddDensityResidue256Conjecture ↔ AcceleratedCollatzConjecture :=
  ⟨acceleratedCollatz_of_highOddDensity, highOddDensity_of_acceleratedCollatz⟩

/-- The explicit survivor list from the ordinary-kernel 256-entry table. -/
abbrev survivorResidues : List ℕ :=
  Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survivorResidues

/-- The explicit complementary list of 219 good residue classes. -/
abbrev goodResidues : List ℕ :=
  Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.goodResidues

private theorem kernel_survives8_iff (r : Fin 256) :
    Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.Survives8 r.val ↔
      Survives8 r.val := by
  change 6 ≤ Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.cycleOdds r.val 8 ↔
    6 ≤ Assembly256.Conditional.CollatzResidueSieve256.orbitOdds r.val 8
  decide +revert

/-- Exact survivor membership on the canonical range. -/
theorem survives8_iff_mem {r : ℕ} (hr : r < 256) :
    Survives8 r ↔ r ∈ survivorResidues :=
  (kernel_survives8_iff ⟨r, hr⟩).symm.trans
    (Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survives8_iff_mem hr)

/-- The computed survivor list has exactly 37 entries. -/
theorem survivor_count : survivorResidues.length = 37 :=
  Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.survivor_count

/-- The computed good list has exactly 219 entries. -/
theorem good_count : goodResidues.length = 219 :=
  Assembly256.Table.Collatz.Level9.ResidueSieve256.Kernel.good_count

/-- The two counts exhaust all 256 residue classes. -/
theorem survivor_good_count : survivorResidues.length + goodResidues.length = 256 := by
  rw [survivor_count, good_count]

/-- The carry disjunction is equivalent to size-only non-persistence. -/
theorem sizeDescentNonPersistence_iff_carryOverflowNonPersistence :
    SizeDescentNonPersistence ↔ CarryOverflowNonPersistence :=
  Assembly256.Integration.CollatzResidueSieve256.sizeDescentNonPersistence_iff_carryOverflowNonPersistence

/-- Carry non-persistence and accelerated convergence have the same strength. -/
theorem carryOverflowNonPersistence_iff_acceleratedCollatz :
    CarryOverflowNonPersistence ↔ AcceleratedCollatzConjecture :=
  Assembly256.Integration.CollatzResidueSieve256.carryOverflowNonPersistence_iff_acceleratedCollatz

/-- [H] A fixed-band cage permits intermediate size increases but yields a final drop. -/
abbrev CarryCage (f : ℕ → ℕ) (s : ℕ) : Prop :=
  Assembly256.Cage.CollatzResidueSieve256.SizeCage.CarryCage f s

/-- Fixed binary size-band membership. -/
abbrev InSizeBand (s n : ℕ) : Prop :=
  Assembly256.Cage.CollatzResidueSieve256.SizeCage.InSizeBand s n

/-- [C] The exact fixed-band induction to strict `Nat.size` descent. -/
theorem exists_size_descent_of_carryCage {f : ℕ → ℕ} {s : ℕ}
    (hcage : CarryCage f s) :
    ∀ n, InSizeBand s n → ∃ k, 1 ≤ k ∧ Nat.size (f^[k] n) < Nat.size n :=
  Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_size_descent_of_carryCage hcage

/-- [H] A bounded-gap fixed-band cage; intermediate orbit points are unrestricted. -/
abbrev BoundedCarryCage (f : ℕ → ℕ) (s B : ℕ) : Prop :=
  Assembly256.Cage.CollatzResidueSieve256.SizeCage.BoundedCarryCage f s B

/-- [C] Bounded local gaps give a bounded final size drop, with nonconsecutive
restart endpoints in the original orbit. -/
theorem exists_bounded_size_descent_of_boundedCarryCage {f : ℕ → ℕ} {s B : ℕ}
    (hs : 1 ≤ s) (hcage : BoundedCarryCage f s B) :
    ∀ n, InSizeBand s n → ∃ k, 1 ≤ k ∧ k ≤ B * (n - 2 ^ (s - 1) + 1) ∧
      Nat.size (f^[k] n) < Nat.size n :=
  Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_bounded_size_descent_of_boundedCarryCage
    hs hcage

/-- Numerical descent at 505 does not itself give a `Nat.size` drop. -/
theorem value_descent_does_not_imply_size_descent :
    acceleratedOrbit 505 8 = 481 ∧ 481 < 505 ∧
      Nat.size (acceleratedOrbit 505 8) = Nat.size 505 := by
  decide

/-- The same orbit has a size-increasing first step. -/
theorem descent_orbit_with_initial_growth :
    acceleratedStep 505 = 758 ∧ Nat.size 505 < Nat.size 758 ∧
      acceleratedOrbit 505 8 < 505 := by
  decide

/-- A nontrivial modulus-16 certificate remains after four steps. -/
theorem mod256_orbit4_mod16 {n m : ℕ} (h : n % 256 = m % 256) :
    acceleratedOrbit n 4 % 16 = acceleratedOrbit m 4 % 16 :=
  Assembly256.Compatibility.CollatzResidueSieve256.mod256_orbit4_mod16 h

/-- A nontrivial modulus-4 certificate remains after six steps. -/
theorem mod256_orbit6_mod4 {n m : ℕ} (h : n % 256 = m % 256) :
    acceleratedOrbit n 6 % 4 = acceleratedOrbit m 6 % 4 :=
  Assembly256.Compatibility.CollatzResidueSieve256.mod256_orbit6_mod4 h

/-- The literal MOD `2^0` conclusion is included but explicitly trivial. -/
theorem mod256_orbit8_mod1 (n m : ℕ) :
    acceleratedOrbit n 8 % 2 ^ 0 = acceleratedOrbit m 8 % 2 ^ 0 := by
  simp only [pow_zero, Nat.mod_one]

end CollatzResidueSieve256

/-!
# Additional canonical Level-9 adapters

These declarations use only the public API exposed by `Api.lean`.  They make
the requested theorem names explicit without altering any sealed component.
The former good-visit/non-growth statement appears only as a proved refutation;
`HighOddDensityResidue256Conjecture` is the sole open residue frontier.
-/

namespace CollatzResidueSieve256

/-- Terras--Euler critical threshold, stated for any exact affine representation.
The arithmetic uses only the displayed identity; no identification of `S` or
`C` with a particular recursion is needed. -/
theorem modular_descent_of_small_odd_count {n k S C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (hAffine : 2 ^ k * acceleratedOrbit n k = 3 ^ S * n + C)
    (hcritical : C < (2 ^ k - 3 ^ S) * n) :
    acceleratedOrbit n k < n := by
  have hle : 3 ^ S ≤ 2 ^ k := Nat.le_of_lt hpow
  have hdecomp : (2 ^ k - 3 ^ S) * n + 3 ^ S * n = 2 ^ k * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have hlt : 3 ^ S * n + C < 2 ^ k * n := by
    calc
      3 ^ S * n + C < 3 ^ S * n + (2 ^ k - 3 ^ S) * n :=
        Nat.add_lt_add_left hcritical _
      _ = (2 ^ k - 3 ^ S) * n + 3 ^ S * n := Nat.add_comm _ _
      _ = 2 ^ k * n := hdecomp
  rw [← hAffine] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- A strict numerical decrease which stays in the same binary-size band
strictly decreases the distance from the band's lower power-of-two edge. -/
theorem distance_to_lower_band_decreases {s x x' : ℕ}
    (hs : 1 ≤ s) (hx : Nat.size x = s) (hx' : Nat.size x' = s)
    (hdecrease : x' < x) :
    x' - 2 ^ (s - 1) < x - 2 ^ (s - 1) := by
  have hlo : 2 ^ (s - 1) ≤ x' := by
    apply Nat.lt_size.mp
    omega
  omega

/-- [H] Numerical descent at every value of one fixed size band. -/
abbrev NumericalDescentCage (f : ℕ → ℕ) (s : ℕ) : Prop :=
  Assembly256.Cage.CollatzResidueSieve256.SizeCage.NumericalDescentCage f s

/-- [C] Repeated numerical descent at every same-band restart forces a final
strict `Nat.size` drop.  Intermediate iterates may increase in size, and the
selected descent endpoints need not be consecutive in the original orbit. -/
theorem value_descent_chain_forces_size_drop {f : ℕ → ℕ} {s : ℕ}
    (hcage : NumericalDescentCage f s) :
    ∀ n, InSizeBand s n → ∃ k, 1 ≤ k ∧ Nat.size (f^[k] n) < Nat.size n :=
  Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_size_descent_of_numericalDescentCage
    hcage

/-- [C] One-step numerical descent at every point of a size band forces a
strict size drop within the requested `2 ^ (s - 1)` accelerated-time bound. -/
theorem oneStep_value_descent_chain_forces_size_drop {f : ℕ → ℕ} {s : ℕ}
    (hs : 1 ≤ s)
    (hcage : Assembly256.Cage.CollatzResidueSieve256.SizeCage.OneStepNumericalDescentCage f s)
    {n : ℕ} (hn : InSizeBand s n) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ^ (s - 1) ∧ Nat.size (f^[k] n) < Nat.size n := by
  have hbounded : Assembly256.Cage.CollatzResidueSieve256.SizeCage.BoundedNumericalDescentCage
      f s 1 := by
    intro m hm
    exact ⟨1, le_rfl, le_rfl, by simpa using hcage m hm⟩
  obtain ⟨k, hk, hkbound, hdesc⟩ :=
    Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_bounded_size_descent_of_boundedNumericalDescentCage
      hs hbounded n hn
  have hb := Assembly256.Cage.CollatzResidueSieve256.SizeCage.band_bounds_of_size_eq hs hn
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    calc
      2 ^ s = 2 ^ ((s - 1) + 1) := by congr 1; omega
      _ = 2 ^ (s - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (s - 1) := by ring
  refine ⟨k, hk, ?_, hdesc⟩
  calc
    k ≤ 1 * (n - 2 ^ (s - 1) + 1) := hkbound
    _ = n - 2 ^ (s - 1) + 1 := by ring
    _ ≤ 2 ^ (s - 1) := by omega

/-- Ordinary decidability of the canonical survivor predicate. -/
instance survives8Decidable (r : ℕ) : Decidable (Survives8 r) :=
  inferInstanceAs (Decidable
    (6 ≤ Assembly256.Conditional.CollatzResidueSieve256.orbitOdds r 8))

/-- The computed survivor filtration on `Finset.range 256` has 37 classes. -/
theorem survivor_finset_card :
    ((Finset.range 256).filter (fun r => Survives8 r)).card = 37 := by
  decide

/-- The complementary good filtration on `Finset.range 256` has 219 classes. -/
theorem good_finset_card :
    ((Finset.range 256).filter (fun r => ¬ Survives8 r)).card = 219 := by
  decide

/-- [X] The former strengthened good-visit/non-growth statement is refuted at
its first boundary value and is not an open residual hypothesis.  Its positive
time would force the prefix condition at `j = 1`, but `505 ↦ 758` increases
binary size from `9` to `10`.  The only open residue frontier retained by this
module is `HighOddDensityResidue256Conjecture`. -/
theorem highOddVisitNonGrowth_residue256_refuted :
    ¬ (∀ n : ℕ, 505 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
      ¬ Survives8 (acceleratedOrbit n m % 256) ∧
      acceleratedOrbit n m ≤ n ∧
      ∀ j ≤ m, Nat.size (acceleratedOrbit n j) ≤ Nat.size n) := by
  intro hH
  obtain ⟨m, hm, _hgood, _hvalue, hsize⟩ := hH 505 le_rfl
  have hfirst := hsize 1 hm
  have horbit : acceleratedOrbit 505 1 = 758 := by decide
  have hsize505 : Nat.size 505 = 9 := by decide
  have hsize758 : Nat.size 758 = 10 := by decide
  rw [horbit, hsize505, hsize758] at hfirst
  omega

end CollatzResidueSieve256

/-!
# Countermodels for overstrong residue-cage formulations

The model in this file is abstract.  It demonstrates a logical gap, not a
counterexample to the Collatz conjecture: later good blocks and local descent
at those blocks do not imply descent from the original point without an
additional non-growth or cumulative-descent hypothesis.
-/

set_option warningAsError true

namespace CollatzResidueSieve256Audit.Countermodels

/-- A two-point oscillation inside `Nat.size = 3`. -/
def oscillate (n : ℕ) : ℕ := if n = 4 then 5 else if n = 5 then 4 else n

/-- The unique good block value in the model. -/
abbrev Good (n : ℕ) : Prop := n = 5

/-- The good value has exactly the local numerical descent supplied by a
finite residue sieve. -/
theorem local_descent_at_good {n : ℕ} (hn : Good n) : oscillate n < n := by
  unfold Good at hn
  subst n
  decide

/-- Starting at either oscillating value, a good block occurs at a positive
time at most two. -/
theorem bounded_good_event {n : ℕ} (hn : n = 4 ∨ n = 5) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ Good (oscillate^[k] n) := by
  rcases hn with rfl | rfl
  · exact ⟨1, by decide, by decide, rfl⟩
  · exact ⟨2, by decide, by decide, by decide⟩

/-- Exact iterates from four: even times give four and odd times give five. -/
theorem oscillate_iterate_four (k : ℕ) :
    oscillate^[k] 4 = if k % 2 = 0 then 4 else 5 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 = 1 := by omega
        simp [hk, hk1, oscillate]
      · have hk0 : k % 2 = 1 := by omega
        have hk1 : (k + 1) % 2 = 0 := by omega
        simp [hk0, hk1, oscillate]

/-- Every iterate from four stays in the original binary-size band. -/
theorem oscillate_same_size (k : ℕ) :
    Nat.size (oscillate^[k] 4) = Nat.size 4 := by
  rw [oscillate_iterate_four]
  by_cases hk : k % 2 = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    decide

/-- Nevertheless, no positive iterate from four has either branch of the
canonical Level-8 size-or-value descent. -/
theorem no_size_or_value_descent_from_four :
    ¬ ∃ k : ℕ, 1 ≤ k ∧
      (Nat.size (oscillate^[k] 4) < Nat.size 4 ∨ oscillate^[k] 4 < 4) := by
  rintro ⟨k, _hk, hsize | hvalue⟩
  · rw [oscillate_same_size k] at hsize
    exact Nat.lt_irrefl _ hsize
  · rw [oscillate_iterate_four] at hvalue
    by_cases hk : k % 2 = 0 <;> simp [hk] at hvalue

/-- The conjunction packages the precise failed inference. -/
theorem good_blocks_without_carry :
    (∀ n : ℕ, n = 4 ∨ n = 5 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ Good (oscillate^[k] n)) ∧
    (∀ n : ℕ, Good n → oscillate n < n) ∧
    (∀ k : ℕ, Nat.size (oscillate^[k] 4) = Nat.size 4) ∧
    ¬ ∃ k : ℕ, 1 ≤ k ∧
      (Nat.size (oscillate^[k] 4) < Nat.size 4 ∨ oscillate^[k] 4 < 4) := by
  exact ⟨fun _ hn => bounded_good_event hn, fun _ hn => local_descent_at_good hn,
    oscillate_same_size, no_size_or_value_descent_from_four⟩


end CollatzResidueSieve256Audit.Countermodels
