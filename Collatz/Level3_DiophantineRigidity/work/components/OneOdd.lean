import Mathlib

set_option warningAsError true

/-!
# Elementary one-odd-step cycle arithmetic

This autonomous component uses the same accelerated-Collatz parity convention as
Levels 1 and 2: `true` records an odd accelerated step.  The correction is
updated after an odd step at time `i` by `c ↦ 3 * c + 2 ^ i`, and is unchanged
by an even step.

All cycle equations used as inputs below are equations in `ℤ`.  In particular,
the proof of the `S = 1` classification never interprets `2 ^ k - 3` as natural
subtraction until after proving `3 ≤ 2 ^ k`.
-/

namespace CollatzDiophantineRigidity

/-- Number of odd accelerated steps in a finite parity prefix. -/
def oddCount (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCount ω k + if ω k then 1 else 0

/-- The additive correction in the exact accelerated-orbit formula. -/
def cycleCorrection (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if ω k then 3 * cycleCorrection ω k + 2 ^ k else cycleCorrection ω k

@[simp] theorem oddCount_zero (ω : ℕ → Bool) : oddCount ω 0 = 0 := rfl

@[simp] theorem cycleCorrection_zero (ω : ℕ → Bool) : cycleCorrection ω 0 = 0 := rfl

theorem oddCount_succ (ω : ℕ → Bool) (k : ℕ) :
    oddCount ω (k + 1) = oddCount ω k + if ω k then 1 else 0 := rfl

theorem cycleCorrection_succ (ω : ℕ → Bool) (k : ℕ) :
    cycleCorrection ω (k + 1) =
      if ω k then 3 * cycleCorrection ω k + 2 ^ k else cycleCorrection ω k := rfl

/-- An even step leaves the correction unchanged. -/
theorem cycleCorrection_succ_of_even (ω : ℕ → Bool) {k : ℕ}
    (hk : ω k = false) : cycleCorrection ω (k + 1) = cycleCorrection ω k := by
  simp [cycleCorrection_succ, hk]

/-- An odd step at time `k` implements `c ↦ 3 * c + 2 ^ k`. -/
theorem cycleCorrection_succ_of_odd (ω : ℕ → Bool) {k : ℕ}
    (hk : ω k = true) :
    cycleCorrection ω (k + 1) = 3 * cycleCorrection ω k + 2 ^ k := by
  simp [cycleCorrection_succ, hk]

/-- The parity count is at most the prefix length; this is proved, not assumed. -/
theorem oddCount_le_length (ω : ℕ → Bool) (k : ℕ) : oddCount ω k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [oddCount_succ]
      split <;> omega

/-- A prefix with no odd steps has zero correction. -/
theorem cycleCorrection_eq_zero_of_oddCount_eq_zero (ω : ℕ → Bool) :
    ∀ k : ℕ, oddCount ω k = 0 → cycleCorrection ω k = 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hcount
      by_cases hk : ω k = true
      · simp [oddCount_succ, hk] at hcount
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        have hprev : oddCount ω k = 0 := by
          simpa [oddCount_succ, hkfalse] using hcount
        rw [cycleCorrection_succ_of_even ω hkfalse]
        exact ih hprev

/-- On an all-even prefix the correction vanishes. -/
theorem cycleCorrection_all_even (k : ℕ) :
    cycleCorrection (fun _ => false) k = 0 := by
  apply cycleCorrection_eq_zero_of_oddCount_eq_zero
  induction k with
  | zero => rfl
  | succ k ih => simpa [oddCount_succ] using ih

/-- On an all-odd prefix the exact correction is `3 ^ k - 2 ^ k`, written
without truncated subtraction. -/
theorem cycleCorrection_all_odd_add_two_pow (k : ℕ) :
    cycleCorrection (fun _ => true) k + 2 ^ k = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [cycleCorrection_succ_of_odd _ rfl]
      simp only [pow_succ]
      nlinarith

/-- A subtraction-free explicit upper bound, valid for every Boolean prefix. -/
theorem cycleCorrection_scaled_bound (ω : ℕ → Bool) (k : ℕ) :
    2 ^ oddCount ω k * (cycleCorrection ω k + 2 ^ k) ≤
      3 ^ oddCount ω k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hk : ω k = true
      · rw [oddCount_succ, cycleCorrection_succ_of_odd ω hk]
        simp only [hk, if_true]
        calc
          2 ^ (oddCount ω k + 1) *
                (3 * cycleCorrection ω k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ oddCount ω k * (cycleCorrection ω k + 2 ^ k)) := by
                simp only [pow_succ]
                ring
          _ ≤ 6 * (3 ^ oddCount ω k * 2 ^ k) := Nat.mul_le_mul_left 6 ih
          _ = 3 ^ (oddCount ω k + 1) * 2 ^ (k + 1) := by
                simp only [pow_succ]
                ring
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        rw [oddCount_succ, cycleCorrection_succ_of_even ω hkfalse]
        simp only [hkfalse]
        calc
          2 ^ oddCount ω k * (cycleCorrection ω k + 2 ^ (k + 1)) ≤
              2 * (2 ^ oddCount ω k * (cycleCorrection ω k + 2 ^ k)) := by
                simp only [pow_succ]
                nlinarith [Nat.zero_le (2 ^ oddCount ω k * cycleCorrection ω k)]
          _ ≤ 2 * (3 ^ oddCount ω k * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 3 ^ oddCount ω k * 2 ^ (k + 1) := by
                simp only [pow_succ]
                ring

/-- The more familiar form with `2 ^ (k - S)`.  Its only subtraction is in an
exponent, justified by the separately proved `S ≤ k`; the stronger scaled form
above needs no such hypothesis. -/
theorem cycleCorrection_bound (ω : ℕ → Bool) (k : ℕ) :
    cycleCorrection ω k + 2 ^ k ≤ 3 ^ oddCount ω k * 2 ^ (k - oddCount ω k) := by
  have hcount : oddCount ω k ≤ k := oddCount_le_length ω k
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ oddCount ω k) _ (by positivity)
  calc
    2 ^ oddCount ω k * (cycleCorrection ω k + 2 ^ k) ≤
        3 ^ oddCount ω k * 2 ^ k := cycleCorrection_scaled_bound ω k
    _ = 2 ^ oddCount ω k *
        (3 ^ oddCount ω k * 2 ^ (k - oddCount ω k)) := by
      have hpow : 2 ^ oddCount ω k * 2 ^ (k - oddCount ω k) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      ring

/-- Exactly one odd step at time `i` makes the correction exactly `2 ^ i`. -/
theorem exists_correction_eq_two_pow_of_oddCount_eq_one (ω : ℕ → Bool) :
    ∀ k : ℕ, oddCount ω k = 1 →
      ∃ i : ℕ, i < k ∧ ω i = true ∧ cycleCorrection ω k = 2 ^ i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      intro hcount
      by_cases hk : ω k = true
      · have hprev : oddCount ω k = 0 := by
          simp [oddCount_succ, hk] at hcount
          omega
        refine ⟨k, Nat.lt_succ_self k, hk, ?_⟩
        rw [cycleCorrection_succ_of_odd ω hk,
          cycleCorrection_eq_zero_of_oddCount_eq_zero ω k hprev]
        simp
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        have hprev : oddCount ω k = 1 := by
          simpa [oddCount_succ, hkfalse] using hcount
        obtain ⟨i, hi, hωi, hcorr⟩ := ih hprev
        refine ⟨i, Nat.lt_succ_of_lt hi, hωi, ?_⟩
        rw [cycleCorrection_succ_of_even ω hkfalse]
        exact hcorr

/-- The empty-prefix cycle equation is valid for every `n`; therefore a
positive-length hypothesis is indispensable in any nontrivial cycle claim. -/
theorem zero_length_cycle_equation (ω : ℕ → Bool) (n : ℕ) :
    (n : ℤ) * ((2 : ℤ) ^ 0 - (3 : ℤ) ^ oddCount ω 0) =
      (cycleCorrection ω 0 : ℤ) := by
  simp

/-- The Diophantine heart of the `S = 1` case.  Both points of the accelerated
`trivial` cycle occur: starting at `1` gives `(n,k,i) = (1,2,0)`, while starting
at `2` gives `(2,2,1)`. -/
theorem oneOdd_equation_classification {n k i : ℕ} (hn : 0 < n) (hik : i < k)
    (hcycle : (n : ℤ) * ((2 : ℤ) ^ k - 3) = (2 : ℤ) ^ i) :
    (n = 1 ∧ k = 2 ∧ i = 0) ∨ (n = 2 ∧ k = 2 ∧ i = 1) := by
  have hnZ : 0 < (n : ℤ) := by exact_mod_cast hn
  by_cases hk : k < 2
  · have hk1 : k = 1 := by omega
    have hi0 : i = 0 := by omega
    subst k
    subst i
    norm_num at hcycle
    omega
  · have hk2 : 2 ≤ k := by omega
    have h3pow : 3 ≤ 2 ^ k := by
      have hmono : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      norm_num at hmono
      omega
    have hdcast : (((2 ^ k - 3 : ℕ) : ℤ)) = (2 : ℤ) ^ k - 3 := by
      rw [Nat.cast_sub h3pow]
      norm_num
    have hnat : n * (2 ^ k - 3) = 2 ^ i := by
      apply Int.ofNat.inj
      change (n : ℤ) * (((2 ^ k - 3 : ℕ) : ℤ)) = (2 : ℤ) ^ i
      rw [hdcast]
      exact hcycle
    have hkpos : 0 < k := by omega
    have heven : 2 ∣ 2 ^ k := dvd_pow_self 2 (Nat.ne_of_gt hkpos)
    have hodd : ¬ 2 ∣ 2 ^ k - 3 := by
      intro hd
      rcases hd with ⟨a, ha⟩
      rcases heven with ⟨b, hb⟩
      have hsub := Nat.sub_add_cancel h3pow
      omega
    have hdvd : 2 ^ k - 3 ∣ 2 ^ i := by
      refine ⟨n, ?_⟩
      simpa [Nat.mul_comm] using hnat.symm
    have hcop : Nat.Coprime (2 ^ k - 3) (2 ^ i) :=
      Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two hodd
    have hd1 : 2 ^ k - 3 = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop (dvd_refl _) hdvd
    have hsub := Nat.sub_add_cancel h3pow
    have hp4 : 2 ^ k = 4 := by omega
    have hk_eq : k = 2 := by
      apply Nat.pow_right_injective (a := 2) (by norm_num)
      norm_num
      exact hp4
    subst k
    have hi2 : i < 2 := hik
    interval_cases i <;> norm_num at hnat ⊢ <;> omega

/-- The first witness is the odd step `1 ↦ 2`. -/
theorem oneOdd_equation_witness_one :
    ((1 : ℕ) : ℤ) * ((2 : ℤ) ^ 2 - 3) = (2 : ℤ) ^ 0 := by
  norm_num

/-- The second witness is the odd step `2 ↦ 1`, at time one when the cycle is
started at `2`.  Hence `n = 1` is not a consequence of `S = 1` alone. -/
theorem oneOdd_equation_witness_two :
    ((2 : ℕ) : ℤ) * ((2 : ℤ) ^ 2 - 3) = (2 : ℤ) ^ 1 := by
  norm_num

/-- Full correction-based `S = 1` classification. -/
theorem oneOdd_cycle_classification {n k : ℕ} {ω : ℕ → Bool} (hn : 0 < n)
    (hcount : oddCount ω k = 1)
    (hcycle : (n : ℤ) * ((2 : ℤ) ^ k - (3 : ℤ) ^ oddCount ω k) =
      (cycleCorrection ω k : ℤ)) :
    ∃ i : ℕ, i < k ∧ ω i = true ∧
      ((n = 1 ∧ k = 2 ∧ i = 0) ∨ (n = 2 ∧ k = 2 ∧ i = 1)) := by
  obtain ⟨i, hi, hωi, hcorr⟩ :=
    exists_correction_eq_two_pow_of_oddCount_eq_one ω k hcount
  have heq : (n : ℤ) * ((2 : ℤ) ^ k - 3) = (2 : ℤ) ^ i := by
    simpa [hcount, hcorr] using hcycle
  exact ⟨i, hi, hωi, oneOdd_equation_classification hn hi heq⟩

/-- Only after adding oddness of the starting value can one select the
`(1,2,0)` representative. -/
theorem oneOdd_cycle_start_eq_one_of_odd {n k : ℕ} {ω : ℕ → Bool} (hn : 0 < n)
    (hnodd : n % 2 = 1) (hcount : oddCount ω k = 1)
    (hcycle : (n : ℤ) * ((2 : ℤ) ^ k - (3 : ℤ) ^ oddCount ω k) =
      (cycleCorrection ω k : ℤ)) : n = 1 := by
  obtain ⟨i, _, _, hclass⟩ := oneOdd_cycle_classification hn hcount hcycle
  rcases hclass with h | h <;> omega

/-- A positive-period cycle equation with no odd steps is impossible. -/
theorem zeroOdd_no_positive_cycle {n k : ℕ} {ω : ℕ → Bool} (hn : 0 < n) (hk : 0 < k)
    (hcount : oddCount ω k = 0)
    (hcycle : (n : ℤ) * ((2 : ℤ) ^ k - (3 : ℤ) ^ oddCount ω k) =
      (cycleCorrection ω k : ℤ)) : False := by
  have hcorr : cycleCorrection ω k = 0 :=
    cycleCorrection_eq_zero_of_oddCount_eq_zero ω k hcount
  have hzero : (n : ℤ) * ((2 : ℤ) ^ k - 1) = 0 := by
    simpa [hcount, hcorr] using hcycle
  have hnZ : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hfac : (2 : ℤ) ^ k - 1 = 0 := (mul_eq_zero.mp hzero).resolve_left hnZ
  have hpZ : (2 : ℤ) ^ k = 1 := by linarith
  have hp : 2 ^ k = 1 := by exact_mod_cast hpZ
  have hmono : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  norm_num at hmono
  omega

/-- A parity word with its only odd step at time zero. -/
def singleOdd (i : ℕ) : ℕ → Bool := fun j => decide (j = i)

/-- Computational verification of the `(1,2,0)` correction data. -/
theorem singleOdd_zero_data : oddCount (singleOdd 0) 2 = 1 ∧
    cycleCorrection (singleOdd 0) 2 = 2 ^ 0 := by
  norm_num [singleOdd, oddCount, cycleCorrection]

/-- Computational verification of the `(2,2,1)` correction data. -/
theorem singleOdd_one_data : oddCount (singleOdd 1) 2 = 1 ∧
    cycleCorrection (singleOdd 1) 2 = 2 ^ 1 := by
  norm_num [singleOdd, oddCount, cycleCorrection]

/-- In particular, the unguarded assertion that a one-odd-step cycle starts at
`1` has a kernel-checked counterexample. -/
theorem oneOdd_does_not_force_start_one :
    ∃ n k i : ℕ, 0 < n ∧ i < k ∧
      (n : ℤ) * ((2 : ℤ) ^ k - 3) = (2 : ℤ) ^ i ∧ n ≠ 1 := by
  refine ⟨2, 2, 1, by norm_num, by norm_num, oneOdd_equation_witness_two, by norm_num⟩

/-- Both representatives package the same `S = 1` recurrence and integer cycle
equation; neither is discarded by an arbitrary choice of cycle base point. -/
theorem oneOdd_trivial_cycle_representatives :
    (oddCount (singleOdd 0) 2 = 1 ∧ cycleCorrection (singleOdd 0) 2 = 1 ∧
      ((1 : ℕ) : ℤ) * ((2 : ℤ) ^ 2 - 3) = (2 : ℤ) ^ 0) ∧
    (oddCount (singleOdd 1) 2 = 1 ∧ cycleCorrection (singleOdd 1) 2 = 2 ∧
      ((2 : ℕ) : ℤ) * ((2 : ℤ) ^ 2 - 3) = (2 : ℤ) ^ 1) := by
  norm_num [singleOdd, oddCount, cycleCorrection]

/-- The accelerated map, with the same modulo-two convention as Levels 1 and 2. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Boolean parity bits sampled on an accelerated orbit. -/
def orbitParity (n : ℕ) : ℕ → Bool :=
  fun i => decide (acceleratedOrbit n i % 2 ≠ 0)

/-- Odd-step count specialized to an accelerated orbit. -/
def orbitOdds (n : ℕ) (k : ℕ) : ℕ := oddCount (orbitParity n) k

/-- Correction specialized to an accelerated orbit. -/
def orbitCorrection (n : ℕ) (k : ℕ) : ℕ := cycleCorrection (orbitParity n) k

theorem orbitCorrection_succ_of_even {n k : ℕ}
    (hk : acceleratedOrbit n k % 2 = 0) :
    orbitCorrection n (k + 1) = orbitCorrection n k := by
  apply cycleCorrection_succ_of_even
  simp [orbitParity, hk]

theorem orbitCorrection_succ_of_odd {n k : ℕ}
    (hk : acceleratedOrbit n k % 2 ≠ 0) :
    orbitCorrection n (k + 1) = 3 * orbitCorrection n k + 2 ^ k := by
  apply cycleCorrection_succ_of_odd
  simp [orbitParity, hk]

/-- Explicit correction bound for an actual accelerated orbit. -/
theorem orbitCorrection_scaled_bound (n k : ℕ) :
    2 ^ orbitOdds n k * (orbitCorrection n k + 2 ^ k) ≤
      3 ^ orbitOdds n k * 2 ^ k := by
  exact cycleCorrection_scaled_bound (orbitParity n) k

/-- Starting the trivial cycle at its odd point gives `(n,k,i) = (1,2,0)`. -/
theorem actual_trivial_cycle_from_one :
    acceleratedOrbit 1 2 = 1 ∧ orbitOdds 1 2 = 1 ∧ orbitCorrection 1 2 = 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, orbitOdds, orbitCorrection,
    orbitParity, oddCount, cycleCorrection]

/-- Starting the same cycle at its even point gives `(n,k,i) = (2,2,1)`. -/
theorem actual_trivial_cycle_from_two :
    acceleratedOrbit 2 2 = 2 ∧ orbitOdds 2 2 = 1 ∧ orbitCorrection 2 2 = 2 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, orbitOdds, orbitCorrection,
    orbitParity, oddCount, cycleCorrection]

end CollatzDiophantineRigidity

#print axioms CollatzDiophantineRigidity.oddCount_zero
#print axioms CollatzDiophantineRigidity.cycleCorrection_zero
#print axioms CollatzDiophantineRigidity.oddCount_succ
#print axioms CollatzDiophantineRigidity.cycleCorrection_succ
#print axioms CollatzDiophantineRigidity.cycleCorrection_succ_of_even
#print axioms CollatzDiophantineRigidity.cycleCorrection_succ_of_odd
#print axioms CollatzDiophantineRigidity.oddCount_le_length
#print axioms CollatzDiophantineRigidity.cycleCorrection_eq_zero_of_oddCount_eq_zero
#print axioms CollatzDiophantineRigidity.cycleCorrection_all_even
#print axioms CollatzDiophantineRigidity.cycleCorrection_all_odd_add_two_pow
#print axioms CollatzDiophantineRigidity.cycleCorrection_scaled_bound
#print axioms CollatzDiophantineRigidity.cycleCorrection_bound
#print axioms CollatzDiophantineRigidity.exists_correction_eq_two_pow_of_oddCount_eq_one
#print axioms CollatzDiophantineRigidity.zero_length_cycle_equation
#print axioms CollatzDiophantineRigidity.oneOdd_equation_classification
#print axioms CollatzDiophantineRigidity.oneOdd_equation_witness_one
#print axioms CollatzDiophantineRigidity.oneOdd_equation_witness_two
#print axioms CollatzDiophantineRigidity.oneOdd_cycle_classification
#print axioms CollatzDiophantineRigidity.oneOdd_cycle_start_eq_one_of_odd
#print axioms CollatzDiophantineRigidity.zeroOdd_no_positive_cycle
#print axioms CollatzDiophantineRigidity.singleOdd_zero_data
#print axioms CollatzDiophantineRigidity.singleOdd_one_data
#print axioms CollatzDiophantineRigidity.oneOdd_does_not_force_start_one
#print axioms CollatzDiophantineRigidity.oneOdd_trivial_cycle_representatives
#print axioms CollatzDiophantineRigidity.acceleratedOrbit_zero
#print axioms CollatzDiophantineRigidity.acceleratedOrbit_succ
#print axioms CollatzDiophantineRigidity.orbitCorrection_succ_of_even
#print axioms CollatzDiophantineRigidity.orbitCorrection_succ_of_odd
#print axioms CollatzDiophantineRigidity.orbitCorrection_scaled_bound
#print axioms CollatzDiophantineRigidity.actual_trivial_cycle_from_one
#print axioms CollatzDiophantineRigidity.actual_trivial_cycle_from_two
