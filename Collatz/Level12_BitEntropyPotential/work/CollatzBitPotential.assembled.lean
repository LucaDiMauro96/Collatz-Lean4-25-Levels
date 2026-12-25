import Mathlib

/-! Level 12: binary Hamming weight, zero bits, trailing blocks and potential.

The literal linear sparse-odd window is refuted at `n = 27` and no implication
from it is retained.  Potential drift remains an open conditional frontier,
not an asserted theorem.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

/-!
# Conditional bit-potential consequences for accelerated Collatz

This standalone component uses only `Mathlib`.  It also records a fatal
counterexample to the literal `LinearBitWindowCollatzConjecture`: at `27`,
no accelerated time has strictly fewer odd than even preceding states.
No implication from that refuted proposition to bit-potential drift is retained.
Potential drift remains an open conditional frontier, and the development from
drift is proved by strong induction on the potential.
-/

namespace Nat

/-- Number of `true` digits in the canonical little-endian binary list.
Lean 4.33.1/Mathlib does not provide `Nat.popCount`, so the standalone module
supplies this definition. -/
def popCount (n : ℕ) : ℕ := n.bits.count true

@[simp] theorem popCount_zero : popCount 0 = 0 := rfl

@[simp] theorem popCount_one : popCount 1 = 1 := rfl

end Nat

namespace CollatzBitPotential

set_option warningAsError true
set_option maxRecDepth 100000

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- Accelerated orbit, based at time zero. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Number of odd states at forward times `0, ..., k-1`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0

/-- Number of zero digits in the canonical binary representation. -/
def zeroBits (n : ℕ) : ℕ := Nat.size n - Nat.popCount n

/-- The additive binary-size/popcount potential. -/
def bitPotential (α β n : ℕ) : ℕ :=
  α * Nat.size n + β * Nat.popCount n

/-- The literal linear sparse-odd-window proposition. -/
def LinearBitWindowCollatzConjecture : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ,
    1 ≤ k ∧ k ≤ c * Nat.size n ∧ 2 * cycleOdds n k < k

/-- `[H]` Open conditional frontier: positive-time potential descent in a
linear initial-size window.  It is not inferred from the refuted linear-window
proposition, and it is not inhabited in this module. -/
def BitPotentialDriftHypothesis : Prop :=
  ∃ α β c : ℕ, 1 ≤ α ∧ 1 ≤ β ∧ 1 ≤ c ∧ ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ,
    1 ≤ k ∧ k ≤ c * Nat.size n ∧
      bitPotential α β (acceleratedOrbit n k) < bitPotential α β n

/-- Accelerated convergence, named but not inhabited here. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, acceleratedOrbit n k = 1

/-- Carry/overflow non-persistence, with its numerical-descent alternative. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨ acceleratedOrbit n k < n)

/-- The ordinary Collatz map. -/
def standardStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Ordinary Collatz orbit, based at time zero. -/
def standardOrbit (n m : ℕ) : ℕ := standardStep^[m] n

/-- Standard convergence, named but not inhabited here. -/
def StandardCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, standardStep^[m] n = 1

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

@[simp] theorem standardOrbit_zero (n : ℕ) : standardOrbit n 0 = n := rfl

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem standardOrbit_succ (n m : ℕ) :
    standardOrbit n (m + 1) = standardStep (standardOrbit n m) := by
  exact Function.iterate_succ_apply' standardStep m n

theorem acceleratedOrbit_add (n j k : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit (acceleratedOrbit n j) k := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep k j n

theorem cycleOdds_succ (n k : ℕ) :
    cycleOdds n (k + 1) = cycleOdds n k +
      if Odd (acceleratedOrbit n k) then 1 else 0 := rfl

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Positivity is preserved by an accelerated step. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : Even n
  · rw [show acceleratedStep n = n / 2 by simp [acceleratedStep, h]]
    obtain ⟨q, hq⟩ := h
    rw [hq]
    exact Nat.div_pos (by omega) (by norm_num)
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [show acceleratedStep n = (3 * n + 1) / 2 by simp [acceleratedStep, h]]
    exact Nat.div_pos (by omega) (by norm_num)

/-- Positivity is inherited by every accelerated iterate. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- The exact `27` prefix anchors, checked by the ordinary kernel. -/
theorem orbit_27_prefix_anchor :
    acceleratedOrbit 27 70 = 1 ∧ cycleOdds 27 70 = 41 ∧
      acceleratedOrbit 27 71 = 2 ∧ cycleOdds 27 71 = 42 := by
  decide

/-- No sparse-odd prefix occurs before the first arrival at `1` from `27`. -/
theorem cycleOdds_27_finite_prefix :
    ∀ k : Fin 70, (k : ℕ) ≤ 2 * cycleOdds 27 k := by
  decide

/-- Exact two-phase tail after `27` reaches the trivial cycle. -/
theorem orbit_27_tail (j : ℕ) :
    acceleratedOrbit 27 (70 + 2 * j) = 1 ∧
      cycleOdds 27 (70 + 2 * j) = 41 + j ∧
      acceleratedOrbit 27 (71 + 2 * j) = 2 ∧
      cycleOdds 27 (71 + 2 * j) = 42 + j := by
  induction j with
  | zero => simpa using orbit_27_prefix_anchor
  | succ j ih =>
      rcases ih with ⟨horbit0, hodds0, horbit1, hodds1⟩
      have htime0 : 70 + 2 * (j + 1) = (71 + 2 * j) + 1 := by omega
      have hstate0 : acceleratedOrbit 27 (70 + 2 * (j + 1)) = 1 := by
        rw [htime0, acceleratedOrbit_succ, horbit1, acceleratedStep_two]
      have hcount0 : cycleOdds 27 (70 + 2 * (j + 1)) = 41 + (j + 1) := by
        rw [htime0, cycleOdds_succ, horbit1]
        simp only [Nat.odd_iff]
        norm_num
        omega
      have htime1 : 71 + 2 * (j + 1) = (70 + 2 * (j + 1)) + 1 := by omega
      have hstate1 : acceleratedOrbit 27 (71 + 2 * (j + 1)) = 2 := by
        rw [htime1, acceleratedOrbit_succ, hstate0, acceleratedStep_one]
      have hcount1 : cycleOdds 27 (71 + 2 * (j + 1)) = 42 + (j + 1) := by
        rw [htime1, cycleOdds_succ, hstate0]
        simp only [Nat.odd_iff]
        norm_num
        omega
      exact ⟨hstate0, hcount0, hstate1, hcount1⟩

/-- At `27`, odd states never become a strict minority. -/
theorem two_mul_cycleOdds_27_ge (k : ℕ) : k ≤ 2 * cycleOdds 27 k := by
  by_cases hk : k < 70
  · exact cycleOdds_27_finite_prefix ⟨k, hk⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 70 ≤ k by omega)
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have htime : 70 + t = 70 + 2 * (t / 2) := by omega
      rw [htime]
      have h := (orbit_27_tail (t / 2)).2.1
      omega
    · have htime : 70 + t = 71 + 2 * (t / 2) := by omega
      rw [htime]
      have h := (orbit_27_tail (t / 2)).2.2.2
      omega

/-- `[P]` The literal linear sparse-odd-window proposition is false. -/
theorem not_linearBitWindowCollatzConjecture :
    ¬ LinearBitWindowCollatzConjecture := by
  rintro ⟨c, _hc, hwindow⟩
  obtain ⟨k, _hkpos, _hkbound, hsparse⟩ := hwindow 27 (by norm_num)
  exact (Nat.not_le_of_gt hsparse) (two_mul_cycleOdds_27_ge k)

/-- `[P]` The five small inputs have explicit `(2,1)` potential-drop witnesses
within window `3 * size n`. -/
theorem small_potential_drift_3_to_7 (n : ℕ) (hn : 3 ≤ n) (hn7 : n ≤ 7) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 * Nat.size n ∧
      bitPotential 2 1 (acceleratedOrbit n k) < bitPotential 2 1 n := by
  interval_cases n
  · exact ⟨5, by decide, by decide, by decide⟩
  · exact ⟨1, by decide, by decide, by decide⟩
  · exact ⟨3, by decide, by decide, by decide⟩
  · exact ⟨1, by decide, by decide, by decide⟩
  · exact ⟨7, by decide, by decide, by decide⟩

/-- `[P]` The proposed large-size inequality is backwards: for positive `s`,
`3 * (s - 1) < 2 * s` is equivalent to `s < 3`, not to `4 ≤ s`. -/
theorem suggested_size_inequality_iff {s : ℕ} (hs : 1 ≤ s) :
    3 * (s - 1) < 2 * s ↔ s < 3 := by
  omega

/-- `[P]` In particular, the first alleged large-size case `s = 4` is false. -/
theorem suggested_size_four_counterexample : ¬ 3 * (4 - 1) < 2 * 4 := by
  decide

/-- `[P]` Odd steps do not satisfy the tempting uniform `+2` bound on the
`(2,1)` potential: at `105`, one odd step increases it by exactly `3`. -/
theorem odd_step_potential_increase_three :
    bitPotential 2 1 (acceleratedStep 105) = bitPotential 2 1 105 + 3 := by
  decide

/-- `[C]` Potential drift gives accelerated convergence.  The induction is on
`bitPotential`, not on the numerical value: a potential drop by itself is not
assumed to be a value drop. -/
theorem acceleratedCollatzConjecture_of_bitPotentialDrift
    (h : BitPotentialDriftHypothesis) : AcceleratedCollatzConjecture := by
  obtain ⟨α, β, c, _hα, _hβ, _hc, hdrift⟩ := h
  intro n hn
  induction hp : bitPotential α β n using Nat.strong_induction_on generalizing n with
  | h p ih =>
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      by_cases hn2 : n = 2
      · subst n
        exact ⟨1, acceleratedStep_two⟩
      obtain ⟨k, _hkpos, _hkbound, hdrop⟩ := hdrift n (by omega)
      let x := acceleratedOrbit n k
      have hxpos : 0 < x := acceleratedOrbit_pos (by omega) k
      have hxdrop : bitPotential α β x < p := by
        rw [← hp]
        exact hdrop
      by_cases hx1 : x = 1
      · exact ⟨k, hx1⟩
      by_cases hx2 : x = 2
      · refine ⟨k + 1, ?_⟩
        rw [acceleratedOrbit_succ]
        change acceleratedStep x = 1
        rw [hx2, acceleratedStep_two]
      obtain ⟨j, hj⟩ := ih (bitPotential α β x) hxdrop x (by omega) rfl
      refine ⟨k + j, ?_⟩
      rw [acceleratedOrbit_add]
      exact hj

/-- Every accelerated state occurs at an exact ordinary-orbit time: an even
accelerated step takes one ordinary step and an odd one takes two. -/
theorem exists_standardOrbit_eq_acceleratedOrbit (n k : ℕ) :
    ∃ m : ℕ, standardOrbit n m = acceleratedOrbit n k := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      by_cases heven : Even (acceleratedOrbit n k)
      · have hmod : acceleratedOrbit n k % 2 = 0 := Nat.even_iff.mp heven
        refine ⟨m + 1, ?_⟩
        rw [standardOrbit_succ, hm, acceleratedOrbit_succ]
        simp [standardStep, acceleratedStep, heven, hmod]
      · have hodd : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp heven
        have hmod : acceleratedOrbit n k % 2 = 1 := Nat.odd_iff.mp hodd
        have h3even : (3 * acceleratedOrbit n k + 1) % 2 = 0 := by omega
        refine ⟨m + 2, ?_⟩
        rw [show m + 2 = (m + 1) + 1 by omega]
        rw [standardOrbit_succ, standardOrbit_succ, hm, acceleratedOrbit_succ]
        simp [standardStep, acceleratedStep, heven, hmod, h3even]

/-- `[C]` Accelerated convergence implies ordinary convergence by the exact
simulation above. -/
theorem standardCollatzConjecture_of_acceleratedCollatz
    (h : AcceleratedCollatzConjecture) : StandardCollatzConjecture := by
  intro n hn
  obtain ⟨k, hk⟩ := h n hn
  obtain ⟨m, hm⟩ := exists_standardOrbit_eq_acceleratedOrbit n k
  exact ⟨m, hm.trans hk⟩

/-- `[C]` Standard convergence from bit-potential drift. -/
theorem standardCollatzConjecture_of_bitPotentialDrift
    (h : BitPotentialDriftHypothesis) : StandardCollatzConjecture :=
  standardCollatzConjecture_of_acceleratedCollatz
    (acceleratedCollatzConjecture_of_bitPotentialDrift h)

/-- `[C]` Carry is derived from convergence, not from a potential witness at
the same time.  Arrival at `1` from `n ≥ 3` has positive time and is itself a
strict numerical descent. -/
theorem carryOverflowNonPersistence_of_acceleratedCollatz
    (h : AcceleratedCollatzConjecture) : CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨k, hk⟩ := h n (by omega)
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  exact ⟨k, hkpos, Or.inr (by rw [hk]; omega)⟩

/-- `[C]` Conditional carry conclusion from bit-potential drift, factored
through accelerated convergence. -/
theorem carryOverflowNonPersistence_of_bitPotentialDrift
    (h : BitPotentialDriftHypothesis) : CarryOverflowNonPersistence :=
  carryOverflowNonPersistence_of_acceleratedCollatz
    (acceleratedCollatzConjecture_of_bitPotentialDrift h)

/-- `[P]` A potential decrease at a fixed time need not be either carry
alternative at that time.  At `85`, one step gives `128`: the `(2,1)` potential
falls from `18` to `17`, while both value and binary size strictly increase. -/
theorem potential_drop_not_same_k_carry :
    bitPotential 2 1 (acceleratedOrbit 85 1) < bitPotential 2 1 85 ∧
      ¬ (Nat.size (acceleratedOrbit 85 1) < Nat.size 85 ∨
        acceleratedOrbit 85 1 < 85) := by
  decide

end CollatzBitPotential
/-! Component A+C: canonical block bounds and initial even runs. -/
namespace Nat
@[simp] theorem popCount_two : popCount 2 = 1 := by
  rfl
@[simp] theorem popCount_two_mul (n : ℕ) : popCount (2 * n) = popCount n := by
  by_cases hn : n = 0
  · subst n
    rfl
  · simp [popCount, Nat.bit0_bits n hn]
@[simp] theorem popCount_two_mul_add_one (n : ℕ) :
    popCount (2 * n + 1) = popCount n + 1 := by
  unfold popCount
  rw [Nat.bit1_bits]
  simp
theorem popCount_le_size (n : ℕ) : popCount n ≤ size n := by
  rw [← size_eq_bits_len]
  exact List.count_le_length
theorem popCount_mul_two_pow (n r : Nat) : popCount (n * 2 ^ r) = popCount n := by
  induction r with
  | zero => simp
  | succ r ih =>
      have h : n * 2 ^ (r + 1) = 2 * (n * 2 ^ r) := by
        rw [pow_succ]
        ring
      rw [h, popCount_two_mul, ih]
theorem popCount_pos {n : Nat} : 0 < n → 0 < popCount n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
      intro _
      cases b with
      | false =>
          have hn : n ≠ 0 := by
            intro hn
            subst n
            have hb : false = true := h rfl
            contradiction
          simpa using ih (Nat.pos_of_ne_zero hn)
      | true => simp
theorem size_mul_two_pow (n r : Nat) (hn : n ≠ 0) :
    Nat.size (n * 2 ^ r) = Nat.size n + r := by
  rw [← Nat.shiftLeft_eq_mul_pow, Nat.size_shiftLeft hn]
end Nat
namespace CollatzBitPotential
@[simp] theorem zeroBits_add_popCount (n : ℕ) :
    zeroBits n + Nat.popCount n = Nat.size n := by
  exact Nat.sub_add_cancel (Nat.popCount_le_size n)
theorem cycleOdds_succ_of_even {n k : ℕ}
    (h : Even (acceleratedOrbit n k)) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  have hno : ¬ Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr h
  simp [cycleOdds, hno]
theorem cycleOdds_succ_of_odd {n k : ℕ}
    (h : Odd (acceleratedOrbit n k)) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]
theorem two_mul_acceleratedStep_of_even {n : ℕ} (h : Even n) :
    2 * acceleratedStep n = n := by
  rw [acceleratedStep, if_pos h]
  exact Nat.two_mul_div_two_of_even h
theorem two_mul_acceleratedStep_of_odd {n : ℕ} (h : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr h
  rw [acceleratedStep, if_neg hne]
  have hnmod : n % 2 = 1 := Nat.odd_iff.mp h
  have hdiv : 2 ∣ 3 * n + 1 := by omega
  have hmul := Nat.div_mul_cancel hdiv
  omega
theorem size_acceleratedStep_add_one_of_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    Nat.size (acceleratedStep n) + 1 = Nat.size n := by
  have hqpos : 0 < n / 2 := Nat.div_pos hn (by norm_num)
  have hmul : n / 2 * 2 = n := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
  have hsize : Nat.size n = Nat.size (n / 2) + 1 := by
    calc
      Nat.size n = Nat.size (n / 2 * 2) := congrArg Nat.size hmul.symm
      _ = Nat.size (n / 2) + 1 := by
        simpa [Nat.shiftLeft_eq_mul_pow] using
          (Nat.size_shiftLeft (m := n / 2) (Nat.ne_of_gt hqpos) 1)
  have hstep : acceleratedStep n = n / 2 := by simp [acceleratedStep, heven]
  rw [hstep, hsize]
theorem size_acceleratedStep_le_add_one_of_odd {n : ℕ} (hodd : Odd n) :
    Nat.size (acceleratedStep n) ≤ Nat.size n + 1 := by
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hnmod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hnlt : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have hpow : 2 * 2 ^ (Nat.size n + 1) = 4 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hupperlt : acceleratedStep n < 2 ^ (Nat.size n + 1) := by
    omega
  exact Nat.size_le.mpr hupperlt
@[simp] theorem popCount_acceleratedStep_of_even {n : ℕ} (heven : Even n) :
    Nat.popCount (acceleratedStep n) = Nat.popCount n := by
  have hstep : acceleratedStep n = n / 2 := by simp [acceleratedStep, heven]
  rw [hstep]
  calc
    Nat.popCount (n / 2) = Nat.popCount (2 * (n / 2)) :=
      (Nat.popCount_two_mul (n / 2)).symm
    _ = Nat.popCount n := congrArg Nat.popCount (Nat.two_mul_div_two_of_even heven)
theorem zeroBits_acceleratedStep_add_one_of_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    zeroBits (acceleratedStep n) + 1 = zeroBits n := by
  have hsize := size_acceleratedStep_add_one_of_even hn heven
  have hpop := popCount_acceleratedStep_of_even heven
  have hle := Nat.popCount_le_size n
  have hleStep := Nat.popCount_le_size (acceleratedStep n)
  unfold zeroBits
  omega
theorem zeroBits_acceleratedStep_of_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    zeroBits n = zeroBits (acceleratedStep n) + 1 :=
  (zeroBits_acceleratedStep_add_one_of_even hn heven).symm
theorem size_orbit_add_k_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkpos : 0 < acceleratedOrbit n k := acceleratedOrbit_pos hn k
      by_cases heven : Even (acceleratedOrbit n k)
      · have htwo : 2 ≤ acceleratedOrbit n k := by
          have hmod : acceleratedOrbit n k % 2 = 0 := Nat.even_iff.mp heven
          omega
        have hsize := size_acceleratedStep_add_one_of_even htwo heven
        rw [acceleratedOrbit_succ, cycleOdds_succ_of_even heven]
        omega
      · have hodd : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp heven
        have hsize := size_acceleratedStep_le_add_one_of_odd hodd
        rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd hodd]
        omega
/-- Equivalent to `size_orbit_add_k_le` by `zeroBits_add_popCount`; this
alias adds no independent zero-bit estimate.  The exact equivalence is
`zeroBits_orbit_block_le_iff_size_orbit_add_k_le`. -/
theorem zeroBits_orbit_block_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    zeroBits (acceleratedOrbit n k) + Nat.popCount (acceleratedOrbit n k) + k ≤
      zeroBits n + Nat.popCount n + 2 * cycleOdds n k := by
  simpa only [zeroBits_add_popCount] using size_orbit_add_k_le hn k
/-- The zero-bit block inequality and the binary-size inequality have exactly
the same truth value, with no positivity or time hypothesis. -/
theorem zeroBits_orbit_block_le_iff_size_orbit_add_k_le (n k : ℕ) :
    (zeroBits (acceleratedOrbit n k) + Nat.popCount (acceleratedOrbit n k) + k ≤
      zeroBits n + Nat.popCount n + 2 * cycleOdds n k) ↔
    (Nat.size (acceleratedOrbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k) := by
  simp only [zeroBits_add_popCount]
theorem bit_edge_values :
    Nat.popCount 0 = 0 ∧ Nat.popCount 1 = 1 ∧ Nat.popCount 2 = 1 ∧
      Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧
      zeroBits 0 = 0 ∧ zeroBits 1 = 0 ∧ zeroBits 2 = 1 := by
  decide
theorem zero_even_step_counterexample :
    acceleratedStep 0 = 0 ∧
      ¬ (zeroBits (acceleratedStep 0) + 1 = zeroBits 0) := by
  decide
theorem one_two_step_values :
    acceleratedStep 1 = 2 ∧ acceleratedStep 2 = 1 ∧
      zeroBits (acceleratedStep 1) = 1 ∧ zeroBits 1 = 0 ∧
      Nat.popCount (acceleratedStep 2) = Nat.popCount 2 ∧
      zeroBits (acceleratedStep 2) + 1 = zeroBits 2 := by
  decide
theorem zero_block_counterexample :
    ¬ (zeroBits (acceleratedOrbit 0 1) + Nat.popCount (acceleratedOrbit 0 1) + 1 ≤
      zeroBits 0 + Nat.popCount 0 + 2 * cycleOdds 0 1) := by
  decide
theorem small_block_checks :
    (zeroBits (acceleratedOrbit 0 0) + Nat.popCount (acceleratedOrbit 0 0) + 0 ≤
      zeroBits 0 + Nat.popCount 0 + 2 * cycleOdds 0 0) ∧
    (zeroBits (acceleratedOrbit 1 1) + Nat.popCount (acceleratedOrbit 1 1) + 1 ≤
      zeroBits 1 + Nat.popCount 1 + 2 * cycleOdds 1 1) ∧
    (zeroBits (acceleratedOrbit 2 1) + Nat.popCount (acceleratedOrbit 2 1) + 1 ≤
      zeroBits 2 + Nat.popCount 2 + 2 * cycleOdds 2 1) := by
  decide
@[simp] theorem zeroBits_zero : zeroBits 0 = 0 := by simp [zeroBits]
@[simp] theorem zeroBits_one : zeroBits 1 = 0 := by simp [zeroBits]
theorem zeroBits_lt_size {n : Nat} (hn : 0 < n) : zeroBits n < Nat.size n := by
  have hle := Nat.popCount_le_size n
  have hpos := Nat.popCount_pos hn
  unfold zeroBits
  omega
theorem zeroBits_mul_two_pow (n r : Nat) (hn : n ≠ 0) :
    zeroBits (n * 2 ^ r) = zeroBits n + r := by
  have hle := Nat.popCount_le_size n
  unfold zeroBits
  rw [Nat.popCount_mul_two_pow, Nat.size_mul_two_pow n r hn]
  omega
@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  simp [acceleratedStep]
theorem acceleratedStep_two_mul (n : Nat) : acceleratedStep (2 * n) = n := by
  simp [acceleratedStep, even_iff_two_dvd]
theorem acceleratedOrbit_succ_shift (n k : Nat) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  simp [acceleratedOrbit, Function.iterate_succ_apply]
theorem acceleratedOrbit_succ_apply (n k : Nat) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  simp [acceleratedOrbit, Function.iterate_succ_apply']
theorem acceleratedOrbit_two_mul (n k : Nat) :
    acceleratedOrbit (2 * n) (k + 1) = acceleratedOrbit n k := by
  rw [acceleratedOrbit_succ_shift, acceleratedStep_two_mul]
theorem acceleratedOrbit_two_pow_mul (m r : Nat) :
    acceleratedOrbit (2 ^ r * m) r = m := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
      have h : 2 ^ (r + 1) * m = 2 * (2 ^ r * m) := by
        rw [pow_succ]
        ring
      rw [h, acceleratedOrbit_two_mul, ih]
theorem acceleratedOrbit_two_pow_mul_of_le {m r k : Nat} (h : k ≤ r) :
    acceleratedOrbit (2 ^ r * m) k = 2 ^ (r - k) * m := by
  have hdecomp : 2 ^ r * m = 2 ^ k * (2 ^ (r - k) * m) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  calc
    acceleratedOrbit (2 ^ r * m) k =
        acceleratedOrbit (2 ^ k * (2 ^ (r - k) * m)) k := by rw [hdecomp]
    _ = 2 ^ (r - k) * m := acceleratedOrbit_two_pow_mul _ _
theorem even_two_pow_mul {m r : Nat} (hr : 0 < r) : Even (2 ^ r * m) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  refine ⟨2 ^ q * m, ?_⟩
  rw [pow_succ]
  ring
theorem acceleratedOrbit_padicValNat_two (n : Nat) :
    acceleratedOrbit n (padicValNat 2 n) = Nat.divMaxPow n 2 := by
  have h := Nat.pow_padicValNat_mul_divMaxPow 2 n
  calc
    acceleratedOrbit n (padicValNat 2 n) =
        acceleratedOrbit (2 ^ padicValNat 2 n * Nat.divMaxPow n 2)
          (padicValNat 2 n) := by rw [h]
    _ = Nat.divMaxPow n 2 := acceleratedOrbit_two_pow_mul _ _
theorem odd_divMaxPow_two {n : Nat} (hn : n ≠ 0) : Odd (Nat.divMaxPow n 2) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_divMaxPow (by decide) hn
theorem even_acceleratedOrbit_of_lt_padicValNat_two {n k : Nat}
    (hk : k < padicValNat 2 n) : Even (acceleratedOrbit n k) := by
  have h := Nat.pow_padicValNat_mul_divMaxPow 2 n
  have hstate : acceleratedOrbit (2 ^ padicValNat 2 n * Nat.divMaxPow n 2) k =
      2 ^ (padicValNat 2 n - k) * Nat.divMaxPow n 2 :=
    acceleratedOrbit_two_pow_mul_of_le (Nat.le_of_lt hk)
  rw [h] at hstate
  rw [hstate]
  exact even_two_pow_mul (Nat.sub_pos_of_lt hk)
theorem odd_acceleratedOrbit_padicValNat_two {n : Nat} (hn : 0 < n) :
    Odd (acceleratedOrbit n (padicValNat 2 n)) := by
  rw [acceleratedOrbit_padicValNat_two]
  exact odd_divMaxPow_two (Nat.ne_of_gt hn)
theorem initial_even_run_eq_padicValNat_two {n r : Nat} (hn : 0 < n)
    (hr : ∀ k < r, Even (acceleratedOrbit n k))
    (hodd : Odd (acceleratedOrbit n r)) : r = padicValNat 2 n := by
  have hnot : ¬ Even (acceleratedOrbit n r) := Nat.not_even_iff_odd.mpr hodd
  by_cases hlt : r < padicValNat 2 n
  · exact (hnot (even_acceleratedOrbit_of_lt_padicValNat_two hlt)).elim
  by_cases hgt : padicValNat 2 n < r
  · have heven := hr (padicValNat 2 n) hgt
    have hodd' := odd_acceleratedOrbit_padicValNat_two hn
    exact ((Nat.not_even_iff_odd.mpr hodd') heven).elim
  omega
theorem initial_even_run_iff {n r : Nat} (hn : 0 < n) :
    ((∀ k < r, Even (acceleratedOrbit n k)) ∧ Odd (acceleratedOrbit n r)) ↔
      r = padicValNat 2 n := by
  constructor
  · rintro ⟨hr, hodd⟩
    exact initial_even_run_eq_padicValNat_two hn hr hodd
  · rintro rfl
    exact ⟨fun _ hk => even_acceleratedOrbit_of_lt_padicValNat_two hk,
      odd_acceleratedOrbit_padicValNat_two hn⟩
theorem acceleratedOrbit_zero_input (k : Nat) : acceleratedOrbit 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [acceleratedOrbit_succ_apply, ih, acceleratedStep_zero]
theorem size_eq_endpoint_add_padicValNat_two {n : Nat} (hn : 0 < n) :
    Nat.size n = Nat.size (acceleratedOrbit n (padicValNat 2 n)) + padicValNat 2 n := by
  have hdecomp := Nat.pow_padicValNat_mul_divMaxPow 2 n
  have hm : Nat.divMaxPow n 2 ≠ 0 := by
    intro hm
    rw [hm, mul_zero] at hdecomp
    exact (Nat.ne_of_gt hn) hdecomp.symm
  rw [acceleratedOrbit_padicValNat_two]
  calc
    Nat.size n = Nat.size (Nat.divMaxPow n 2 * 2 ^ padicValNat 2 n) := by
      rw [Nat.mul_comm, hdecomp]
    _ = Nat.size (Nat.divMaxPow n 2) + padicValNat 2 n :=
      Nat.size_mul_two_pow _ _ hm
theorem zeroBits_eq_endpoint_add_padicValNat_two {n : Nat} (hn : 0 < n) :
    zeroBits n = zeroBits (acceleratedOrbit n (padicValNat 2 n)) + padicValNat 2 n := by
  have hdecomp := Nat.pow_padicValNat_mul_divMaxPow 2 n
  have hm : Nat.divMaxPow n 2 ≠ 0 := by
    intro hm
    rw [hm, mul_zero] at hdecomp
    exact (Nat.ne_of_gt hn) hdecomp.symm
  rw [acceleratedOrbit_padicValNat_two]
  calc
    zeroBits n = zeroBits (Nat.divMaxPow n 2 * 2 ^ padicValNat 2 n) := by
      rw [Nat.mul_comm, hdecomp]
    _ = zeroBits (Nat.divMaxPow n 2) + padicValNat 2 n :=
      zeroBits_mul_two_pow _ _ hm
theorem padicValNat_two_le_zeroBits {n : Nat} (hn : 0 < n) :
    padicValNat 2 n ≤ zeroBits n := by
  rw [zeroBits_eq_endpoint_add_padicValNat_two hn]
  omega
theorem initial_even_run_length_bounds {n : Nat} (hn : 0 < n) :
    padicValNat 2 n ≤ zeroBits n ∧ zeroBits n < Nat.size n :=
  ⟨padicValNat_two_le_zeroBits hn, zeroBits_lt_size hn⟩
theorem edge_one : padicValNat 2 1 = 0 ∧ zeroBits 1 = 0 ∧ Nat.size 1 = 1 := by
  simp
theorem edge_one_strict : zeroBits 1 < Nat.size 1 := by simp
theorem edge_two : padicValNat 2 2 = 1 ∧ zeroBits 2 = 1 ∧ Nat.size 2 = 2 := by
  have hsize : Nat.size 2 = 2 := by
    have h := Nat.size_mul_two_pow 1 1 (by decide)
    norm_num at h ⊢
    exact h
  have hpc : Nat.popCount 2 = 1 := by simp
  refine ⟨by simp, ?_, hsize⟩
  rw [zeroBits, hpc, hsize]
theorem edge_zero_not_strict : ¬ zeroBits 0 < Nat.size 0 := by simp
theorem edge_zero :
    padicValNat 2 0 = 0 ∧ zeroBits 0 = 0 ∧ Nat.size 0 = 0 ∧
      ∀ k, Even (acceleratedOrbit 0 k) := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro k
  rw [acceleratedOrbit_zero_input]
  exact Even.zero
end CollatzBitPotential
/-! Component B: exact trailing-one blocks. -/
namespace Nat
@[simp] theorem popCount_bit (b : Bool) (n : Nat) (h : n = 0 → b = true) :
    popCount (Nat.bit b n) = b.toNat + popCount n := by
  rw [popCount, Nat.bits_append_bit n b h]
  cases b <;> simp [popCount, Nat.add_comm]
@[simp] theorem popCount_bit_false {n : Nat} (_hn : n ≠ 0) :
    popCount (Nat.bit false n) = popCount n := by
  simp
@[simp] theorem popCount_bit_true (n : Nat) :
    popCount (Nat.bit true n) = popCount n + 1 := by
  simpa [Nat.add_comm] using popCount_bit true n (fun _ => rfl)
theorem popCount_two_pow_mul_sub_one (r m : Nat) (hm : 0 < m) :
    Nat.popCount (2 ^ r * m - 1) = Nat.popCount (m - 1) + r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hp : 0 < 2 ^ r * m := Nat.mul_pos (Nat.pow_pos (by decide)) hm
      have hbit : 2 ^ (r + 1) * m - 1 = Nat.bit true (2 ^ r * m - 1) := by
        have hpow : 2 ^ (r + 1) * m = 2 * (2 ^ r * m) := by
          rw [pow_succ]
          ring
        calc
          2 ^ (r + 1) * m - 1 = 2 * (2 ^ r * m) - 1 := by rw [hpow]
          _ = 2 * (2 ^ r * m - 1) + 1 := by omega
          _ = Nat.bit true (2 ^ r * m - 1) := by simp [Nat.bit_val]
      rw [hbit, Nat.popCount_bit_true, ih]
      omega
theorem size_two_pow_mul_sub_one (r m : Nat) (hm : 0 < m) :
    Nat.size (2 ^ r * m - 1) = Nat.size (m - 1) + r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hp : 0 < 2 ^ r * m := Nat.mul_pos (Nat.pow_pos (by decide)) hm
      have hbit : 2 ^ (r + 1) * m - 1 = Nat.bit true (2 ^ r * m - 1) := by
        have hpow : 2 ^ (r + 1) * m = 2 * (2 ^ r * m) := by
          rw [pow_succ]
          ring
        calc
          2 ^ (r + 1) * m - 1 = 2 * (2 ^ r * m) - 1 := by rw [hpow]
          _ = 2 * (2 ^ r * m - 1) + 1 := by omega
          _ = Nat.bit true (2 ^ r * m - 1) := by simp [Nat.bit_val]
      rw [hbit, Nat.size_bit (Nat.bit_ne_zero_iff.mpr (fun _ => rfl)), ih]
      omega
end Nat
namespace CollatzBitPotential
theorem popCount_of_add_one_eq_two_pow_mul {n r m : Nat}
    (hm : 0 < m) (hn : n + 1 = 2 ^ r * m) :
    Nat.popCount n = Nat.popCount (m - 1) + r := by
  have hn' : n = 2 ^ r * m - 1 := by omega
  subst n
  exact Nat.popCount_two_pow_mul_sub_one r m hm
private theorem odd_pos {m : Nat} (hm : Odd m) : 0 < m := by
  rcases hm with ⟨k, hk⟩
  omega
private theorem odd_pred_of_even {a : Nat} (ha : Even a) (hpos : 0 < a) :
    Odd (a - 1) := by
  rw [Nat.odd_iff]
  have hmod := Nat.even_iff.mp ha
  omega
private theorem even_pred_of_odd {a : Nat} (ha : Odd a) : Even (a - 1) := by
  rw [Nat.even_iff]
  have hmod := Nat.odd_iff.mp ha
  have hpos : 0 < a := odd_pos ha
  omega
private theorem even_block_factor {r m i : Nat} (hi : i < r) :
    Even (3 ^ i * 2 ^ (r - i) * m) := by
  refine ⟨3 ^ i * 2 ^ (r - i - 1) * m, ?_⟩
  have hri : r - i = (r - i - 1) + 1 := by omega
  have hpow : 2 ^ (r - i) = 2 * 2 ^ (r - i - 1) := by
    calc
      2 ^ (r - i) = 2 ^ ((r - i - 1) + 1) := congrArg (fun t : Nat => 2 ^ t) hri
      _ = 2 * 2 ^ (r - i - 1) := by rw [pow_succ]; ring
  rw [hpow]
  ring
private theorem orbit_trailing_ones_aux {n r m : Nat} (hm : 0 < m)
    (hn : n + 1 = 2 ^ r * m) : ∀ i ≤ r,
      acceleratedOrbit n i = 3 ^ i * 2 ^ (r - i) * m - 1 := by
  intro i
  induction i with
  | zero =>
      intro hi
      simp only [acceleratedOrbit, Function.iterate_zero_apply, pow_zero, one_mul,
        Nat.sub_zero]
      omega
  | succ i ih =>
      intro hir
      have hlt : i < r := by omega
      simp only [acceleratedOrbit, Function.iterate_succ_apply']
      change acceleratedStep (acceleratedOrbit n i) = _
      rw [ih (by omega)]
      let C := 3 ^ i * 2 ^ (r - i - 1) * m
      have hC : 0 < C := by
        dsimp [C]
        positivity
      have hri : r - i = (r - i - 1) + 1 := by omega
      have hri' : r - (i + 1) = r - i - 1 := by omega
      have hA : 3 ^ i * 2 ^ (r - i) * m = 2 * C := by
        have hpow : 2 ^ (r - i) = 2 * 2 ^ (r - i - 1) := by
          calc
            2 ^ (r - i) = 2 ^ ((r - i - 1) + 1) :=
              congrArg (fun t : Nat => 2 ^ t) hri
            _ = 2 * 2 ^ (r - i - 1) := by rw [pow_succ]; ring
        dsimp [C]
        rw [hpow]
        ring
      have hB : 3 ^ (i + 1) * 2 ^ (r - (i + 1)) * m = 3 * C := by
        dsimp [C]
        rw [hri', pow_succ]
        ring
      rw [hA, hB]
      have hodd : Odd (2 * C - 1) := odd_pred_of_even ⟨C, by omega⟩ (by omega)
      rw [show acceleratedStep (2 * C - 1) = (3 * (2 * C - 1) + 1) / 2 by
        simp [acceleratedStep, Nat.not_even_iff_odd.mpr hodd]]
      have hnum : 3 * (2 * C - 1) + 1 = 2 * (3 * C - 1) := by omega
      rw [hnum]
      exact Nat.mul_div_cancel_left _ (by decide)
theorem odd_acceleratedOrbit_of_add_one_eq_two_pow_mul {n r m : Nat}
    (hm : Odd m) (hn : n + 1 = 2 ^ r * m) {k : Nat} (hk : k < r) :
    Odd (acceleratedOrbit n k) := by
  rw [orbit_trailing_ones_aux (odd_pos hm) hn k (Nat.le_of_lt hk)]
  exact odd_pred_of_even (even_block_factor hk)
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (odd_pos hm))
theorem acceleratedOrbit_of_add_one_eq_two_pow_mul {n r m : Nat}
    (hm : Odd m) (hn : n + 1 = 2 ^ r * m) :
    acceleratedOrbit n r = 3 ^ r * m - 1 := by
  rw [orbit_trailing_ones_aux (odd_pos hm) hn r (le_refl r)]
  simp
theorem even_acceleratedOrbit_of_add_one_eq_two_pow_mul {n r m : Nat}
    (hm : Odd m) (hn : n + 1 = 2 ^ r * m) :
    Even (acceleratedOrbit n r) := by
  rw [acceleratedOrbit_of_add_one_eq_two_pow_mul hm hn]
  exact even_pred_of_odd ((by decide : Odd 3).pow.mul hm)
theorem size_of_add_one_eq_two_pow_mul {n r m : Nat}
    (hm : 0 < m) (hn : n + 1 = 2 ^ r * m) :
    Nat.size n = Nat.size (m - 1) + r := by
  have hn' : n = 2 ^ r * m - 1 := by omega
  subst n
  exact Nat.size_two_pow_mul_sub_one r m hm
theorem zeroBits_of_add_one_eq_two_pow_mul {n r m : Nat}
    (hm : 0 < m) (hn : n + 1 = 2 ^ r * m) :
    zeroBits n = zeroBits (m - 1) := by
  have hn' : n = 2 ^ r * m - 1 := by omega
  subst n
  unfold zeroBits
  rw [Nat.size_two_pow_mul_sub_one r m hm, Nat.popCount_two_pow_mul_sub_one r m hm]
  exact Nat.add_sub_add_right _ _ _
theorem bitPotential_of_add_one_eq_two_pow_mul {n r m : Nat}
    (hm : 0 < m) (hn : n + 1 = 2 ^ r * m) (α β : Nat) :
    bitPotential α β n = bitPotential α β (m - 1) + (α + β) * r := by
  have hn' : n = 2 ^ r * m - 1 := by omega
  subst n
  unfold bitPotential
  rw [Nat.size_two_pow_mul_sub_one r m hm, Nat.popCount_two_pow_mul_sub_one r m hm]
  ring
theorem initial_trailing_one_variation_r1 {n m : Nat}
    (hm : Odd m) (hn : n + 1 = 2 ^ 1 * m) (α β : Nat) :
    Nat.size n = Nat.size (m - 1) + 1 ∧
      Nat.popCount n = Nat.popCount (m - 1) + 1 ∧
      zeroBits n = zeroBits (m - 1) ∧
      bitPotential α β n = bitPotential α β (m - 1) + (α + β) := by
  have hp := odd_pos hm
  exact ⟨size_of_add_one_eq_two_pow_mul hp hn,
    popCount_of_add_one_eq_two_pow_mul hp hn,
    zeroBits_of_add_one_eq_two_pow_mul hp hn, by
      simpa using bitPotential_of_add_one_eq_two_pow_mul hp hn α β⟩
theorem initial_trailing_one_variation_r2 {n m : Nat}
    (hm : Odd m) (hn : n + 1 = 2 ^ 2 * m) (α β : Nat) :
    Nat.size n = Nat.size (m - 1) + 2 ∧
      Nat.popCount n = Nat.popCount (m - 1) + 2 ∧
      zeroBits n = zeroBits (m - 1) ∧
      bitPotential α β n = bitPotential α β (m - 1) + (α + β) * 2 := by
  have hp := odd_pos hm
  exact ⟨size_of_add_one_eq_two_pow_mul hp hn,
    popCount_of_add_one_eq_two_pow_mul hp hn,
    zeroBits_of_add_one_eq_two_pow_mul hp hn,
    bitPotential_of_add_one_eq_two_pow_mul hp hn α β⟩
theorem initial_trailing_one_variation_r3 {n m : Nat}
    (hm : Odd m) (hn : n + 1 = 2 ^ 3 * m) (α β : Nat) :
    Nat.size n = Nat.size (m - 1) + 3 ∧
      Nat.popCount n = Nat.popCount (m - 1) + 3 ∧
      zeroBits n = zeroBits (m - 1) ∧
      bitPotential α β n = bitPotential α β (m - 1) + (α + β) * 3 := by
  have hp := odd_pos hm
  exact ⟨size_of_add_one_eq_two_pow_mul hp hn,
    popCount_of_add_one_eq_two_pow_mul hp hn,
    zeroBits_of_add_one_eq_two_pow_mul hp hn,
    bitPotential_of_add_one_eq_two_pow_mul hp hn α β⟩
theorem initial_trailing_one_variation_r4 {n m : Nat}
    (hm : Odd m) (hn : n + 1 = 2 ^ 4 * m) (α β : Nat) :
    Nat.size n = Nat.size (m - 1) + 4 ∧
      Nat.popCount n = Nat.popCount (m - 1) + 4 ∧
      zeroBits n = zeroBits (m - 1) ∧
      bitPotential α β n = bitPotential α β (m - 1) + (α + β) * 4 := by
  have hp := odd_pos hm
  exact ⟨size_of_add_one_eq_two_pow_mul hp hn,
    popCount_of_add_one_eq_two_pow_mul hp hn,
    zeroBits_of_add_one_eq_two_pow_mul hp hn,
    bitPotential_of_add_one_eq_two_pow_mul hp hn α β⟩
theorem no_uniform_endpoint_zeroBits_variation_r1 :
    ¬ ∃ d : Nat, ∀ m : Nat, Odd m →
      zeroBits (3 ^ 1 * m - 1) = zeroBits (m - 1) + d := by
  rintro ⟨d, hd⟩
  have h1 := hd 1 (by decide)
  have h3 := hd 3 (by decide)
  change zeroBits 2 = zeroBits 0 + d at h1
  change zeroBits 8 = zeroBits 2 + d at h3
  have z0 : zeroBits 0 = 0 := by decide
  have z2 : zeroBits 2 = 1 := by decide
  have z8 : zeroBits 8 = 3 := by decide
  rw [z2, z0] at h1
  rw [z8, z2] at h3
  omega
theorem no_uniform_endpoint_zeroBits_variation_r2 :
    ¬ ∃ d : Nat, ∀ m : Nat, Odd m →
      zeroBits (3 ^ 2 * m - 1) = zeroBits (m - 1) + d := by
  rintro ⟨d, hd⟩
  have h1 := hd 1 (by decide)
  have h3 := hd 3 (by decide)
  change zeroBits 8 = zeroBits 0 + d at h1
  change zeroBits 26 = zeroBits 2 + d at h3
  have z0 : zeroBits 0 = 0 := by decide
  have z2 : zeroBits 2 = 1 := by decide
  have z8 : zeroBits 8 = 3 := by decide
  have z26 : zeroBits 26 = 2 := by decide
  rw [z8, z0] at h1
  rw [z26, z2] at h3
  omega
theorem no_uniform_endpoint_zeroBits_variation_r3 :
    ¬ ∃ d : Nat, ∀ m : Nat, Odd m →
      zeroBits (3 ^ 3 * m - 1) = zeroBits (m - 1) + d := by
  rintro ⟨d, hd⟩
  have h1 := hd 1 (by decide)
  have h3 := hd 3 (by decide)
  change zeroBits 26 = zeroBits 0 + d at h1
  change zeroBits 80 = zeroBits 2 + d at h3
  have z0 : zeroBits 0 = 0 := by decide
  have z2 : zeroBits 2 = 1 := by decide
  have z26 : zeroBits 26 = 2 := by decide
  have z80 : zeroBits 80 = 5 := by decide
  rw [z26, z0] at h1
  rw [z80, z2] at h3
  omega
theorem no_uniform_endpoint_zeroBits_variation_r4 :
    ¬ ∃ d : Nat, ∀ m : Nat, Odd m →
      zeroBits (3 ^ 4 * m - 1) = zeroBits (m - 1) + d := by
  rintro ⟨d, hd⟩
  have h1 := hd 1 (by decide)
  have h3 := hd 3 (by decide)
  change zeroBits 80 = zeroBits 0 + d at h1
  change zeroBits 242 = zeroBits 2 + d at h3
  have z0 : zeroBits 0 = 0 := by decide
  have z2 : zeroBits 2 = 1 := by decide
  have z80 : zeroBits 80 = 5 := by decide
  have z242 : zeroBits 242 = 3 := by decide
  rw [z80, z0] at h1
  rw [z242, z2] at h3
  omega
theorem small_r_two_one_potential_values :
    bitPotential 2 1 1 = 3 ∧ bitPotential 2 1 (acceleratedOrbit 1 1) = 5 ∧
    bitPotential 2 1 3 = 6 ∧ bitPotential 2 1 (acceleratedOrbit 3 2) = 9 ∧
    bitPotential 2 1 7 = 9 ∧ bitPotential 2 1 (acceleratedOrbit 7 3) = 13 ∧
    bitPotential 2 1 15 = 12 ∧ bitPotential 2 1 (acceleratedOrbit 15 4) = 16 := by
  decide
theorem small_r_two_one_potential_not_dropping :
    ¬ bitPotential 2 1 (acceleratedOrbit 1 1) < bitPotential 2 1 1 ∧
    ¬ bitPotential 2 1 (acceleratedOrbit 3 2) < bitPotential 2 1 3 ∧
    ¬ bitPotential 2 1 (acceleratedOrbit 7 3) < bitPotential 2 1 7 ∧
    ¬ bitPotential 2 1 (acceleratedOrbit 15 4) < bitPotential 2 1 15 := by
  decide
theorem trailing_one_block {n r m : Nat}
    (hm : Odd m) (hr : 1 ≤ r) (hn : n + 1 = 2 ^ r * m) :
    (∀ k < r, Odd (acceleratedOrbit n k)) ∧
    acceleratedOrbit n r = 3 ^ r * m - 1 ∧
    Even (acceleratedOrbit n r) ∧
    Nat.popCount n = Nat.popCount (m - 1) + r := by
  have _hr := hr
  exact ⟨fun _ hk => odd_acceleratedOrbit_of_add_one_eq_two_pow_mul hm hn hk,
    acceleratedOrbit_of_add_one_eq_two_pow_mul hm hn,
    even_acceleratedOrbit_of_add_one_eq_two_pow_mul hm hn,
    popCount_of_add_one_eq_two_pow_mul (odd_pos hm) hn⟩
end CollatzBitPotential
/-! Component D: executable window audit and the n=27 counterexample. -/
namespace CollatzBitPotential
def scan (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n, 0)
  | k + 1 =>
      let s := scan n k
      (acceleratedStep s.1, s.2 + if Odd s.1 then 1 else 0)
def GoodTime (n : ℕ) (k : ℕ) : Prop :=
  2 * cycleOdds n k < k
def FastGoodTime (n : ℕ) (k : ℕ) : Prop :=
  2 * (scan n k).2 < k
instance fastGoodTimeDecidable (n k : ℕ) : Decidable (FastGoodTime n k) := by
  unfold FastGoodTime
  infer_instance
@[simp] theorem scan_zero (n : ℕ) : scan n 0 = (n, 0) := rfl
theorem scan_succ (n k : ℕ) :
    scan n (k + 1) =
      (acceleratedStep (scan n k).1,
       (scan n k).2 + if Odd (scan n k).1 then 1 else 0) := rfl
theorem scan_fst (n k : ℕ) : (scan n k).1 = acceleratedOrbit n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [acceleratedOrbit_succ, ← ih]
      rfl
theorem cycleOdds_eq_scan (n k : ℕ) : cycleOdds n k = (scan n k).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [cycleOdds, scan_succ, ih, scan_fst]
theorem cycleOdds_eq_count (n k : ℕ) :
    cycleOdds n k = Nat.count (fun i ↦ Odd (acceleratedOrbit n i)) k := by
  induction k with
  | zero => simp [cycleOdds]
  | succ k ih => rw [cycleOdds, Nat.count_succ, ih]
theorem fastGoodTime_iff (n k : ℕ) : FastGoodTime n k ↔ GoodTime n k := by
  unfold FastGoodTime GoodTime
  rw [cycleOdds_eq_scan]
def findGoodFrom (n start : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 =>
      if FastGoodTime n start then some start else findGoodFrom n (start + 1) fuel
def findGood (n bound : ℕ) : Option ℕ :=
  findGoodFrom n 1 bound
theorem findGoodFrom_some {n start fuel k : ℕ}
    (h : findGoodFrom n start fuel = some k) :
    start ≤ k ∧ k < start + fuel ∧ GoodTime n k := by
  induction fuel generalizing start with
  | zero => simp [findGoodFrom] at h
  | succ fuel ih =>
      rw [findGoodFrom] at h
      by_cases hg : FastGoodTime n start
      · simp [hg] at h
        subst k
        exact ⟨le_rfl, by omega, (fastGoodTime_iff n start).mp hg⟩
      · rw [if_neg hg] at h
        obtain ⟨hlo, hhi, hgood⟩ := ih h
        exact ⟨by omega, by omega, hgood⟩
theorem findGoodFrom_none {n start fuel : ℕ}
    (h : findGoodFrom n start fuel = none) :
    ∀ k, start ≤ k → k < start + fuel → ¬ GoodTime n k := by
  induction fuel generalizing start with
  | zero => intro k hlo hhi; omega
  | succ fuel ih =>
      rw [findGoodFrom] at h
      by_cases hg : FastGoodTime n start
      · simp [hg] at h
      · have hg' : ¬ GoodTime n start :=
          fun hgood ↦ hg ((fastGoodTime_iff n start).mpr hgood)
        rw [if_neg hg] at h
        intro k hlo hhi
        by_cases hk : k = start
        · simpa [hk] using hg'
        · exact ih h k (by omega) (by omega)
theorem findGood_some {n bound k : ℕ} (h : findGood n bound = some k) :
    1 ≤ k ∧ k ≤ bound ∧ GoodTime n k := by
  obtain ⟨hlo, hhi, hg⟩ := findGoodFrom_some h
  exact ⟨hlo, by omega, hg⟩
theorem findGoodFrom_some_before {n start fuel k : ℕ}
    (h : findGoodFrom n start fuel = some k) :
    ∀ j, start ≤ j → j < k → ¬ GoodTime n j := by
  induction fuel generalizing start with
  | zero => simp [findGoodFrom] at h
  | succ fuel ih =>
      rw [findGoodFrom] at h
      by_cases hg : FastGoodTime n start
      · simp [hg] at h
        subst k
        intro j hlo hhi
        omega
      · rw [if_neg hg] at h
        intro j hlo hhi
        by_cases hj : j = start
        · subst j
          exact fun hgood ↦ hg ((fastGoodTime_iff n start).mpr hgood)
        · exact ih h j (by omega) hhi
theorem findGood_none {n bound : ℕ} (h : findGood n bound = none) :
    ∀ k, 1 ≤ k → k ≤ bound → ¬ GoodTime n k := by
  intro k hlo hhi
  exact findGoodFrom_none h k hlo (by omega)
theorem findGood_some_first {n bound k : ℕ} (h : findGood n bound = some k) :
    1 ≤ k ∧ k ≤ bound ∧ GoodTime n k ∧
      ∀ j, 1 ≤ j → j < k → ¬ GoodTime n j := by
  obtain ⟨hk1, hkb, hg⟩ := findGood_some h
  exact ⟨hk1, hkb, hg, findGoodFrom_some_before h⟩
def chunkCertified (c start len : ℕ) : Bool :=
  (List.range len).all fun i ↦
    (findGood (start + i) (c * Nat.size (start + i))).isSome
theorem chunkCertified_sound {c start len : ℕ} (h : chunkCertified c start len = true)
    (n : ℕ) (hlo : start ≤ n) (hhi : n < start + len) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ c * Nat.size n ∧ GoodTime n k := by
  have hmem : n - start ∈ List.range len := List.mem_range.mpr (by omega)
  have hi := List.all_eq_true.mp h (n - start) hmem
  have hn : start + (n - start) = n := by omega
  rw [hn] at hi
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hi
  exact ⟨k, findGood_some hk⟩
theorem chunkCertified_sound_union {c start left right : ℕ}
    (hl : chunkCertified c start left = true)
    (hr : chunkCertified c (start + left) right = true)
    (n : ℕ) (hlo : start ≤ n) (hhi : n < start + left + right) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ c * Nat.size n ∧ GoodTime n k := by
  by_cases hn : n < start + left
  · exact chunkCertified_sound hl n hlo hn
  · exact chunkCertified_sound hr n (by omega) (by omega)
theorem scan_27_70 : scan 27 70 = (1, 41) := by
  decide
theorem orbit_27_70 : acceleratedOrbit 27 70 = 1 := by
  rw [← scan_fst, scan_27_70]
theorem cycleOdds_27_70 : cycleOdds 27 70 = 41 := by
  rw [cycleOdds_eq_scan, scan_27_70]
theorem cycleOdds_27_71 : cycleOdds 27 71 = 42 := by
  rw [cycleOdds_succ, orbit_27_70, cycleOdds_27_70]
  norm_num
theorem cycle_27 (j : ℕ) :
    acceleratedOrbit 27 (70 + 2 * j) = 1 ∧
    cycleOdds 27 (70 + 2 * j) = 41 + j ∧
    acceleratedOrbit 27 (71 + 2 * j) = 2 ∧
    cycleOdds 27 (71 + 2 * j) = 42 + j := by
  induction j with
  | zero =>
      have hodd : acceleratedOrbit 27 71 = 2 := by
        rw [show 71 = 70 + 1 by norm_num, acceleratedOrbit_succ, orbit_27_70]
        decide
      exact ⟨orbit_27_70, cycleOdds_27_70, hodd, cycleOdds_27_71⟩
  | succ j ih =>
      obtain ⟨horbit0, hodds0, horbit1, hodds1⟩ := ih
      have htime0 : 70 + 2 * (j + 1) = (71 + 2 * j) + 1 := by omega
      have htime1 : 71 + 2 * (j + 1) = (70 + 2 * (j + 1)) + 1 := by omega
      have horbit0' : acceleratedOrbit 27 (70 + 2 * (j + 1)) = 1 := by
        rw [htime0, acceleratedOrbit_succ, horbit1]
        decide
      have hodds0' : cycleOdds 27 (70 + 2 * (j + 1)) = 41 + (j + 1) := by
        rw [htime0, cycleOdds_succ, horbit1, hodds1]
        norm_num; omega
      refine ⟨horbit0', hodds0', ?_, ?_⟩
      · rw [htime1, acceleratedOrbit_succ, horbit0']
        decide
      · rw [htime1, cycleOdds_succ, horbit0', hodds0']
        norm_num; omega
theorem cycleOdds_27_initial :
    ∀ k ∈ Finset.range 70, k ≤ 2 * cycleOdds 27 k := by
  simp only [cycleOdds_eq_scan]
  decide
theorem no_goodTime_27 (k : ℕ) : ¬ GoodTime 27 k := by
  unfold GoodTime
  by_cases hk : k < 70
  · have h := cycleOdds_27_initial k (Finset.mem_range.mpr hk)
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
    let j := t / 2
    have hdiv : t % 2 + 2 * j = t := by
      exact Nat.mod_add_div t 2
    have hmod := Nat.mod_two_eq_zero_or_one t
    have hp := cycle_27 j
    rcases hmod with hmod | hmod
    · have ht : 70 + t = 70 + 2 * j := by omega
      rw [ht, hp.2.1]
      omega
    · have ht : 70 + t = 71 + 2 * j := by omega
      rw [ht, hp.2.2.2]
      omega
theorem chunk_3_7 : chunkCertified 12 3 4 = true := by decide
theorem chunk_7_11 : chunkCertified 12 7 4 = true := by decide
theorem chunk_11_15 : chunkCertified 12 11 4 = true := by decide
theorem chunk_15_19 : chunkCertified 12 15 4 = true := by decide
theorem chunk_19_23 : chunkCertified 12 19 4 = true := by decide
theorem chunk_23_27 : chunkCertified 12 23 4 = true := by decide
theorem bitWindow_12_below_27 :
    ∀ n : ℕ, 3 ≤ n → n < 27 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12 * Nat.size n ∧ GoodTime n k := by
  intro n hlo hhi
  by_cases h11 : n < 11
  · exact chunkCertified_sound_union chunk_3_7 chunk_7_11 n hlo (by omega)
  by_cases h19 : n < 19
  · exact chunkCertified_sound_union chunk_11_15 chunk_15_19 n (by omega) (by omega)
  by_cases h23 : n < 23
  · exact chunkCertified_sound chunk_19_23 n (by omega) (by omega)
  · exact chunkCertified_sound chunk_23_27 n (by omega) (by omega)
theorem no_window_27 (c : ℕ) :
    ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ c * Nat.size 27 ∧ GoodTime 27 k := by
  rintro ⟨k, hk1, hkbound, hkgood⟩
  exact no_goodTime_27 k hkgood
theorem bitWindow_12_16384_false :
    ¬ ∀ n : ℕ, 3 ≤ n → n < 16384 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12 * Nat.size n ∧ GoodTime n k := by
  intro h
  obtain ⟨k, hk1, hkbound, hkgood⟩ := h 27 (by norm_num) (by norm_num)
  exact no_goodTime_27 k hkgood
theorem linearBitWindowCollatzConjecture_false :
    ¬ LinearBitWindowCollatzConjecture := by
  rintro ⟨c, hc, h⟩
  obtain ⟨k, hk1, hkbound, hkgood⟩ := h 27 (by norm_num)
  exact no_goodTime_27 k hkgood
end CollatzBitPotential
/-! Component F: adversarial finite anchors. -/
namespace CollatzBitPotential.Audit
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0
def zeroBits (n : ℕ) : ℕ := Nat.size n - Nat.popCount n
def bitPotential (α β n : ℕ) : ℕ :=
  α * Nat.size n + β * Nat.popCount n
def UniformBlockDrop (r : ℕ) : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ 2 ^ r * m - 1 →
    bitPotential 2 1 (3 ^ r * m - 1) < bitPotential 2 1 (2 ^ r * m - 1)
def UniformBlockNonDrop (r : ℕ) : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ 2 ^ r * m - 1 →
    bitPotential 2 1 (2 ^ r * m - 1) ≤ bitPotential 2 1 (3 ^ r * m - 1)
theorem not_uniformBlockDrop_of_witness {r m : ℕ} (hm : Odd m)
    (hn : 3 ≤ 2 ^ r * m - 1)
    (h : ¬ bitPotential 2 1 (3 ^ r * m - 1) <
      bitPotential 2 1 (2 ^ r * m - 1)) : ¬ UniformBlockDrop r :=
  fun H => h (H m hm hn)
theorem not_uniformBlockNonDrop_of_witness {r m : ℕ} (hm : Odd m)
    (hn : 3 ≤ 2 ^ r * m - 1)
    (h : ¬ bitPotential 2 1 (2 ^ r * m - 1) ≤
      bitPotential 2 1 (3 ^ r * m - 1)) : ¬ UniformBlockNonDrop r :=
  fun H => h (H m hm hn)
theorem popCount_api_anchors :
    Nat.popCount 0 = 0 ∧ Nat.popCount 1 = 1 ∧ Nat.popCount 2 = 1 ∧
      Nat.popCount 3 = 2 ∧ Nat.popCount 19 = 3 ∧ Nat.popCount 20 = 2 ∧
      Nat.popCount 85 = 4 ∧ Nat.popCount 128 = 1 := by
  decide
theorem edge_zero :
    Nat.size 0 = 0 ∧ Nat.popCount 0 = 0 ∧ zeroBits 0 = 0 ∧
      acceleratedStep 0 = 0 := by
  decide
theorem edge_one :
    Nat.size 1 = 1 ∧ Nat.popCount 1 = 1 ∧ zeroBits 1 = 0 ∧
      acceleratedStep 1 = 2 ∧ zeroBits 1 < Nat.size 1 := by
  decide
theorem edge_two :
    Nat.size 2 = 2 ∧ Nat.popCount 2 = 1 ∧ zeroBits 2 = 1 ∧
      acceleratedStep 2 = 1 ∧
      zeroBits (acceleratedStep 2) + 1 = zeroBits 2 := by
  decide
theorem zeroBits_strict_fails_at_zero : ¬ zeroBits 0 < Nat.size 0 := by
  decide
theorem dropping_block_rows :
    (acceleratedOrbit 85 1 = 128 ∧ Even 128 ∧
      bitPotential 2 1 128 < bitPotential 2 1 85) ∧
    (acceleratedOrbit 683 2 = 1538 ∧ Even 1538 ∧
      bitPotential 2 1 1538 < bitPotential 2 1 683) ∧
    (acceleratedOrbit 759 3 = 2564 ∧ Even 2564 ∧
      bitPotential 2 1 2564 < bitPotential 2 1 759) ∧
    (acceleratedOrbit 9711 4 = 49166 ∧ Even 49166 ∧
      bitPotential 2 1 49166 < bitPotential 2 1 9711) := by
  decide
theorem dropping_block_bit_values :
    (Nat.size 85 = 7 ∧ Nat.popCount 85 = 4 ∧
      Nat.size 128 = 8 ∧ Nat.popCount 128 = 1) ∧
    (Nat.size 683 = 10 ∧ Nat.popCount 683 = 6 ∧
      Nat.size 1538 = 11 ∧ Nat.popCount 1538 = 3) ∧
    (Nat.size 759 = 10 ∧ Nat.popCount 759 = 8 ∧
      Nat.size 2564 = 12 ∧ Nat.popCount 2564 = 3) ∧
    (Nat.size 9711 = 14 ∧ Nat.popCount 9711 = 10 ∧
      Nat.size 49166 = 16 ∧ Nat.popCount 49166 = 5) := by
  decide
theorem trailing_one_input_formula_anchors :
    (Nat.size 85 = Nat.size 42 + 1 ∧
      Nat.popCount 85 = Nat.popCount 42 + 1 ∧ zeroBits 85 = zeroBits 42) ∧
    (Nat.size 683 = Nat.size 170 + 2 ∧
      Nat.popCount 683 = Nat.popCount 170 + 2 ∧ zeroBits 683 = zeroBits 170) ∧
    (Nat.size 759 = Nat.size 94 + 3 ∧
      Nat.popCount 759 = Nat.popCount 94 + 3 ∧ zeroBits 759 = zeroBits 94) ∧
    (Nat.size 9711 = Nat.size 606 + 4 ∧
      Nat.popCount 9711 = Nat.popCount 606 + 4 ∧
      zeroBits 9711 = zeroBits 606) := by
  decide
theorem trailing_one_wrong_popcount_formula :
    ¬ Nat.popCount (2 ^ 1 * 3 - 1) = Nat.popCount 3 + 1 := by
  decide
theorem trailing_one_wrong_size_formula :
    ¬ Nat.size (2 ^ 4 * 1 - 1) = Nat.size 1 + 4 := by
  decide
theorem uniformBlockDrop_one_false : ¬ UniformBlockDrop 1 :=
  not_uniformBlockDrop_of_witness (r := 1) (m := 3) (by decide) (by decide) (by decide)
theorem uniformBlockNonDrop_one_false : ¬ UniformBlockNonDrop 1 :=
  not_uniformBlockNonDrop_of_witness (r := 1) (m := 43) (by decide) (by decide) (by decide)
theorem uniformBlockDrop_two_false : ¬ UniformBlockDrop 2 :=
  not_uniformBlockDrop_of_witness (r := 2) (m := 1) (by decide) (by decide) (by decide)
theorem uniformBlockNonDrop_two_false : ¬ UniformBlockNonDrop 2 :=
  not_uniformBlockNonDrop_of_witness (r := 2) (m := 171) (by decide) (by decide) (by decide)
theorem uniformBlockDrop_three_false : ¬ UniformBlockDrop 3 :=
  not_uniformBlockDrop_of_witness (r := 3) (m := 1) (by decide) (by decide) (by decide)
theorem uniformBlockNonDrop_three_false : ¬ UniformBlockNonDrop 3 :=
  not_uniformBlockNonDrop_of_witness (r := 3) (m := 95) (by decide) (by decide) (by decide)
theorem uniformBlockDrop_four_false : ¬ UniformBlockDrop 4 :=
  not_uniformBlockDrop_of_witness (r := 4) (m := 1) (by decide) (by decide) (by decide)
theorem uniformBlockNonDrop_four_false : ¬ UniformBlockNonDrop 4 :=
  not_uniformBlockNonDrop_of_witness (r := 4) (m := 607) (by decide) (by decide) (by decide)
theorem potential_drop_not_same_time_carry_19 :
    acceleratedOrbit 19 8 = 20 ∧
      bitPotential 2 1 (acceleratedOrbit 19 8) < bitPotential 2 1 19 ∧
      ¬ (Nat.size (acceleratedOrbit 19 8) < Nat.size 19 ∨
        acceleratedOrbit 19 8 < 19) := by
  decide
theorem potential_drop_not_same_time_carry_35 :
    acceleratedOrbit 35 3 = 40 ∧
      bitPotential 2 1 35 = 15 ∧ bitPotential 2 1 40 = 14 ∧
      Nat.size 35 = Nat.size 40 ∧ 35 ≤ 40 := by
  decide
theorem suggested_size_inequality_iff {s : ℕ} (hs : 1 ≤ s) :
    3 * (s - 1) < 2 * s ↔ s < 3 := by
  omega
theorem sparse_size_drop_not_potential_drop_850 :
    acceleratedOrbit 850 3 = 319 ∧ cycleOdds 850 3 = 1 ∧
      2 * cycleOdds 850 3 < 3 ∧ 3 ≤ 1 * Nat.size 850 ∧
      Nat.size (acceleratedOrbit 850 3) < Nat.size 850 ∧
      Nat.popCount 850 = 5 ∧ Nat.popCount 319 = 7 ∧
      bitPotential 2 1 850 = 25 ∧ bitPotential 2 1 319 = 25 := by
  decide
end CollatzBitPotential.Audit
