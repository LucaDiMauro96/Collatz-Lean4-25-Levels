import Mathlib

set_option warningAsError true
set_option autoImplicit false

/-!
# Truncated transfer: identity and exact counterexamples

This file is the direction-C component.  `truncTransferWithPreimages` is the
periodic extension to `Fin (2 ^ (K + 1))`, followed by the two-preimage
transfer average.  The only facts needed about the two preimages are that
both reduce to the original residue modulo `2 ^ K`.

The concrete adapter for the canonical `transferOp` is in
`TruncTransfer.adapter.inc.lean`.  No spectral or global Collatz assertion is
made here.
-/

namespace CollatzTransferOperator

open scoped BigOperators

/-- Rational observables on residues modulo `2 ^ K`. -/
abbrev Obs (K : ℕ) := Fin (2 ^ K) → ℚ

/-- Reduce an extended residue modulo `2 ^ K`. -/
def finReduce (K : ℕ) (x : Fin (2 ^ (K + 1))) : Fin (2 ^ K) :=
  ⟨x.val % 2 ^ K, Nat.mod_lt _ (by positivity)⟩

@[simp] theorem finReduce_val (K : ℕ) (x : Fin (2 ^ (K + 1))) :
    (finReduce K x).val = x.val % 2 ^ K := rfl

theorem finReduce_eq_of_val_mod {K : ℕ} {x : Fin (2 ^ (K + 1))}
    {r : Fin (2 ^ K)} (h : x.val % 2 ^ K = r.val) : finReduce K x = r := by
  apply Fin.ext
  exact h

/-- Periodic extension of an observable to the next residue space. -/
def periodicExtend (K : ℕ) (μ : Obs K) : Obs (K + 1) :=
  fun x => μ (finReduce K x)

/-- Two-preimage transfer average, parameterized only by the preimage maps. -/
def transferWithPreimages {K : ℕ}
    (even odd : Fin (2 ^ K) → Fin (2 ^ (K + 1))) (ρ : Obs (K + 1)) : Obs K :=
  fun r => (1 / 2 : ℚ) * (ρ (even r) + ρ (odd r))

/-- Periodic extension followed by the two-preimage transfer average. -/
def truncTransferWithPreimages {K : ℕ}
    (even odd : Fin (2 ^ K) → Fin (2 ^ (K + 1))) (μ : Obs K) : Obs K :=
  transferWithPreimages even odd (periodicExtend K μ)

/-- The truncated transfer is the identity: both preimages have the same
reduction, so the average is `(1 / 2) * (μ r + μ r)`. -/
theorem truncTransferWithPreimages_eq_self {K : ℕ}
    (even odd : Fin (2 ^ K) → Fin (2 ^ (K + 1))) (μ : Obs K)
    (he : ∀ r, (even r).val % 2 ^ K = r.val)
    (ho : ∀ r, (odd r).val % 2 ^ K = r.val) :
    truncTransferWithPreimages (K := K) even odd μ = μ := by
  funext r
  simp only [truncTransferWithPreimages, transferWithPreimages, periodicExtend]
  rw [finReduce_eq_of_val_mod (he r), finReduce_eq_of_val_mod (ho r)]
  ring

/-- Function-level form of `truncTransferWithPreimages_eq_self`. -/
theorem truncTransferWithPreimages_eq_id {K : ℕ}
    (even odd : Fin (2 ^ K) → Fin (2 ^ (K + 1)))
    (he : ∀ r, (even r).val % 2 ^ K = r.val)
    (ho : ∀ r, (odd r).val % 2 ^ K = r.val) :
    truncTransferWithPreimages (K := K) even odd = id := by
  funext μ
  exact truncTransferWithPreimages_eq_self even odd μ he ho

/-- Total mass of a finite rational observable. -/
def mass {K : ℕ} (μ : Obs K) : ℚ := ∑ r, μ r

/-- The all-ones observable, normalized as in the transfer problem. -/
def uniform (K : ℕ) : Obs K := fun _ => 1

/-- A two-state, nonzero, mean-zero vector whenever `i ≠ j`. -/
def twoState {K : ℕ} (i j : Fin (2 ^ K)) : Obs K :=
  Pi.single i (1 : ℚ) - Pi.single j (1 : ℚ)

/-- A nonnegative nonuniform perturbation of the all-ones vector. -/
def nonuniformDensity {K : ℕ} (i j : Fin (2 ^ K)) : Obs K :=
  uniform K + twoState i j

@[simp] theorem twoState_apply_left {K : ℕ} {i j : Fin (2 ^ K)}
    (hij : i ≠ j) : twoState i j i = 1 := by
  classical
  simp [twoState, hij]

@[simp] theorem twoState_apply_right {K : ℕ} {i j : Fin (2 ^ K)}
    (hij : i ≠ j) : twoState i j j = -1 := by
  classical
  simp [twoState, hij]

@[simp] theorem twoState_apply_of_ne {K : ℕ} {i j r : Fin (2 ^ K)}
    (hri : r ≠ i) (hrj : r ≠ j) : twoState i j r = 0 := by
  classical
  simp [twoState, hri, hrj]

theorem mass_twoState {K : ℕ} (i j : Fin (2 ^ K)) : mass (twoState i j) = 0 := by
  classical
  simp [mass, twoState, Finset.sum_sub_distrib]

theorem twoState_ne_zero {K : ℕ} {i j : Fin (2 ^ K)}
    (hij : i ≠ j) : twoState i j ≠ 0 := by
  intro h
  have hi := congrFun h i
  norm_num [twoState, hij] at hi

theorem nonuniformDensity_nonneg {K : ℕ} {i j : Fin (2 ^ K)}
    (hij : i ≠ j) : ∀ r, 0 ≤ nonuniformDensity i j r := by
  classical
  intro r
  by_cases hri : r = i
  · subst r
    norm_num [nonuniformDensity, uniform, twoState, hij]
  by_cases hrj : r = j
  · subst r
    norm_num [nonuniformDensity, uniform, twoState, hij]
  · simp [nonuniformDensity, uniform, twoState, hri, hrj]

theorem nonuniformDensity_ne_uniform {K : ℕ} {i j : Fin (2 ^ K)}
    (hij : i ≠ j) : nonuniformDensity i j ≠ uniform K := by
  intro h
  have hi := congrFun h i
  norm_num [nonuniformDensity, uniform, twoState, hij] at hi

theorem mass_nonuniformDensity {K : ℕ} (i j : Fin (2 ^ K)) :
    mass (nonuniformDensity i j) = mass (uniform K) := by
  classical
  simp [mass, nonuniformDensity, twoState, Finset.sum_add_distrib]

/-- Mass preservation, immediate from the identity theorem. -/
theorem mass_truncTransferWithPreimages {K : ℕ}
    (even odd : Fin (2 ^ K) → Fin (2 ^ (K + 1))) (μ : Obs K)
    (he : ∀ r, (even r).val % 2 ^ K = r.val)
    (ho : ∀ r, (odd r).val % 2 ^ K = r.val) :
    mass (truncTransferWithPreimages (K := K) even odd μ) = mass μ := by
  rw [truncTransferWithPreimages_eq_self even odd μ he ho]

/-- Positivity preservation, immediate from the identity theorem. -/
theorem truncTransferWithPreimages_nonneg {K : ℕ}
    (even odd : Fin (2 ^ K) → Fin (2 ^ (K + 1))) (μ : Obs K)
    (he : ∀ r, (even r).val % 2 ^ K = r.val)
    (ho : ∀ r, (odd r).val % 2 ^ K = r.val)
    (hμ : ∀ r, 0 ≤ μ r) : ∀ r, 0 ≤ truncTransferWithPreimages (K := K) even odd μ r := by
  simpa only [truncTransferWithPreimages_eq_self even odd μ he ho] using hμ

/-- Every observable is stationary; in particular there is no uniqueness. -/
theorem stationary_truncTransferWithPreimages {K : ℕ}
    (even odd : Fin (2 ^ K) → Fin (2 ^ (K + 1))) (μ : Obs K)
    (he : ∀ r, (even r).val % 2 ^ K = r.val)
    (ho : ∀ r, (odd r).val % 2 ^ K = r.val) :
    truncTransferWithPreimages (K := K) even odd μ = μ :=
  truncTransferWithPreimages_eq_self even odd μ he ho

/-- The all-ones observable is stationary, but only as one point in the
whole stationary space. -/
theorem uniform_stationary_truncTransferWithPreimages {K : ℕ}
    (even odd : Fin (2 ^ K) → Fin (2 ^ (K + 1)))
    (he : ∀ r, (even r).val % 2 ^ K = r.val)
    (ho : ∀ r, (odd r).val % 2 ^ K = r.val) :
    truncTransferWithPreimages (K := K) even odd (uniform K) = uniform K :=
  truncTransferWithPreimages_eq_self even odd (uniform K) he ho

/-- Iterating an identity operator does nothing. -/
theorem iterate_of_eq_id {α : Type*} {T : α → α} (hT : T = id) (n : ℕ) (x : α) :
    T^[n] x = x := by
  simp [hT, Function.iterate_id]

/-- Every vector is stationary for an identity operator. -/
theorem stationary_of_eq_id {α : Type*} {T : α → α} (hT : T = id) (x : α) :
    T x = x := by
  simp [hT]

/-- REFUTED: contraction by any factor `c < 1`, after any number of steps,
on any nonzero vector.  This is valid for every norm on every normed additive
commutative group, hence in particular for the finite sup norm on `Obs K`. -/
theorem no_iterated_contraction_of_eq_id {E : Type*} [NormedAddCommGroup E]
    {T : E → E} (hT : T = id) {x : E} (hx : x ≠ 0) {c : ℝ} (hc : c < 1)
    (n : ℕ) : ¬ ‖T^[n] x‖ ≤ c * ‖x‖ := by
  intro hle
  rw [iterate_of_eq_id hT n x] at hle
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  nlinarith

/-- REFUTED: convergence of the iterates of an identity operator to any
other limit.  This includes mixing to uniform and decay of mean-zero vectors. -/
theorem not_tendsto_of_eq_id {E : Type*} [TopologicalSpace E] [T2Space E]
    {T : E → E} (hT : T = id) {x y : E} (hxy : x ≠ y) :
    ¬ Filter.Tendsto (fun n : ℕ => T^[n] x) Filter.atTop (nhds y) := by
  intro ht
  have ht' : Filter.Tendsto (fun _ : ℕ => x) Filter.atTop (nhds y) := by
    simpa only [iterate_of_eq_id hT] using ht
  have hyx : y = x := tendsto_nhds_unique ht' tendsto_const_nhds
  exact hxy hyx.symm

/-- Exact mean-zero witness at states `1` and `2`, for `K = 4`. -/
def meanZero4 : Obs 4 := twoState (1 : Fin (2 ^ 4)) (2 : Fin (2 ^ 4))

/-- Exact mean-zero witness at states `1` and `2`, for `K = 6`. -/
def meanZero6 : Obs 6 := twoState (1 : Fin (2 ^ 6)) (2 : Fin (2 ^ 6))

/-- Nonuniform nonnegative same-mass witness at states `1` and `2`, `K = 4`. -/
def nonuniform4 : Obs 4 :=
  nonuniformDensity (1 : Fin (2 ^ 4)) (2 : Fin (2 ^ 4))

/-- Nonuniform nonnegative same-mass witness at states `1` and `2`, `K = 6`. -/
def nonuniform6 : Obs 6 :=
  nonuniformDensity (1 : Fin (2 ^ 6)) (2 : Fin (2 ^ 6))

theorem mass_meanZero4 : mass meanZero4 = 0 := by
  exact mass_twoState _ _

theorem mass_meanZero6 : mass meanZero6 = 0 := by
  exact mass_twoState _ _

theorem meanZero4_ne_zero : meanZero4 ≠ 0 := by
  unfold meanZero4
  apply twoState_ne_zero
  decide

theorem meanZero6_ne_zero : meanZero6 ≠ 0 := by
  unfold meanZero6
  apply twoState_ne_zero
  decide

theorem nonuniform4_nonneg : ∀ r, 0 ≤ nonuniform4 r := by
  unfold nonuniform4
  apply nonuniformDensity_nonneg
  decide

theorem nonuniform6_nonneg : ∀ r, 0 ≤ nonuniform6 r := by
  unfold nonuniform6
  apply nonuniformDensity_nonneg
  decide

theorem nonuniform4_ne_uniform : nonuniform4 ≠ uniform 4 := by
  unfold nonuniform4
  apply nonuniformDensity_ne_uniform
  decide

theorem nonuniform6_ne_uniform : nonuniform6 ≠ uniform 6 := by
  unfold nonuniform6
  apply nonuniformDensity_ne_uniform
  decide

theorem mass_nonuniform4 : mass nonuniform4 = mass (uniform 4) := by
  exact mass_nonuniformDensity _ _

theorem mass_nonuniform6 : mass nonuniform6 = mass (uniform 6) := by
  exact mass_nonuniformDensity _ _

/-- REFUTED at `K = 4`: every contraction factor below one on the explicit
nonzero mean-zero vector, even after arbitrarily many iterations. -/
theorem no_meanZero_contraction_4 {T : Obs 4 → Obs 4} (hT : T = id)
    {c : ℝ} (hc : c < 1) (n : ℕ) :
    ¬ ‖T^[n] meanZero4‖ ≤ c * ‖meanZero4‖ :=
  no_iterated_contraction_of_eq_id hT meanZero4_ne_zero hc n

/-- REFUTED at `K = 6`: every contraction factor below one on the explicit
nonzero mean-zero vector, even after arbitrarily many iterations. -/
theorem no_meanZero_contraction_6 {T : Obs 6 → Obs 6} (hT : T = id)
    {c : ℝ} (hc : c < 1) (n : ℕ) :
    ¬ ‖T^[n] meanZero6‖ ≤ c * ‖meanZero6‖ :=
  no_iterated_contraction_of_eq_id hT meanZero6_ne_zero hc n

/-- REFUTED at `K = 4`: mixing/decay of the explicit mean-zero vector to zero. -/
theorem no_meanZero_mixing_4 {T : Obs 4 → Obs 4} (hT : T = id) :
    ¬ Filter.Tendsto (fun n : ℕ => T^[n] meanZero4) Filter.atTop (nhds 0) :=
  not_tendsto_of_eq_id hT meanZero4_ne_zero

/-- REFUTED at `K = 6`: mixing/decay of the explicit mean-zero vector to zero. -/
theorem no_meanZero_mixing_6 {T : Obs 6 → Obs 6} (hT : T = id) :
    ¬ Filter.Tendsto (fun n : ℕ => T^[n] meanZero6) Filter.atTop (nhds 0) :=
  not_tendsto_of_eq_id hT meanZero6_ne_zero

/-- A nonuniform nonnegative observable with the same mass as `uniform 4`
is stationary whenever the truncated operator is the identity. -/
theorem nonuniform4_stationary {T : Obs 4 → Obs 4} (hT : T = id) :
    T nonuniform4 = nonuniform4 :=
  stationary_of_eq_id hT nonuniform4

/-- The analogous nonuniform stationary witness for `K = 6`. -/
theorem nonuniform6_stationary {T : Obs 6 → Obs 6} (hT : T = id) :
    T nonuniform6 = nonuniform6 :=
  stationary_of_eq_id hT nonuniform6

/-- REFUTED at `K = 4`: mixing of the nonuniform stationary state to uniform. -/
theorem no_nonuniform_mixing_4 {T : Obs 4 → Obs 4} (hT : T = id) :
    ¬ Filter.Tendsto (fun n : ℕ => T^[n] nonuniform4) Filter.atTop
      (nhds (uniform 4)) :=
  not_tendsto_of_eq_id hT nonuniform4_ne_uniform

/-- REFUTED at `K = 6`: mixing of the nonuniform stationary state to uniform. -/
theorem no_nonuniform_mixing_6 {T : Obs 6 → Obs 6} (hT : T = id) :
    ¬ Filter.Tendsto (fun n : ℕ => T^[n] nonuniform6) Filter.atTop
      (nhds (uniform 6)) :=
  not_tendsto_of_eq_id hT nonuniform6_ne_uniform

end CollatzTransferOperator
