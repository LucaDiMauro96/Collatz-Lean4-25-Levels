import Mathlib

/-!
Reusable definitions and elementary API for accelerated Collatz prefixes.

`parityWord n k` is a chronological list: its entry at zero-based position `j`
is the parity of `acceleratedOrbit n j`.  The `List.ofFn` representation gives
length, lookup and extensionality directly.  Both successor decompositions are
proved: append the last bit for end induction, and split off the first bit for
residue and tail induction.
-/

namespace CollatzNonDescentRigidity

set_option warningAsError true
set_option autoImplicit false

/-- One accelerated Collatz step; an odd step includes its first halving. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting value. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The Boolean parity observable, with `true` meaning odd. -/
def parityBit (n : ℕ) : Bool := decide (Odd n)

/-- The infinite chronological parity vector of an accelerated orbit. -/
def parityVector (n j : ℕ) : Bool := parityBit (acceleratedOrbit n j)

/-- The first `k` orbit parities in chronological order. -/
def parityWord (n k : ℕ) : List Bool :=
  List.ofFn (fun j : Fin k => parityVector n j.val)

/-- Number of odd inputs to the first `k` accelerated steps. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Even (acceleratedOrbit n k) then 0 else 1

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

@[simp] theorem parityVector_zero (n : ℕ) : parityVector n 0 = parityBit n := rfl

@[simp] theorem parityWord_zero (n : ℕ) : parityWord n 0 = [] := by
  simp [parityWord]

@[simp] theorem parityWord_length (n k : ℕ) : (parityWord n k).length = k := by
  simp [parityWord]

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem acceleratedOrbit_succ_apply (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

@[simp] theorem acceleratedOrbit_one (n : ℕ) :
    acceleratedOrbit n 1 = acceleratedStep n := by
  simpa using acceleratedOrbit_succ n 0

theorem acceleratedOrbit_add (n j k : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit (acceleratedOrbit n j) k := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep k j n

theorem parityVector_succ (n k : ℕ) :
    parityVector n (k + 1) = parityVector (acceleratedStep n) k := by
  simp [parityVector, acceleratedOrbit_succ_apply]

theorem parityVector_succ' (n k : ℕ) :
    parityVector n (k + 1) = parityBit (acceleratedStep (acceleratedOrbit n k)) := by
  simp [parityVector, acceleratedOrbit_succ]

@[simp] theorem parityBit_of_odd {n : ℕ} (h : Odd n) : parityBit n = true := by
  simp [parityBit, h]

@[simp] theorem parityBit_of_even {n : ℕ} (h : Even n) : parityBit n = false := by
  have hn : ¬Odd n := Nat.not_odd_iff_even.mpr h
  simp [parityBit, hn]

@[simp] theorem parityBit_eq_true {n : ℕ} : parityBit n = true ↔ Odd n := by
  simp [parityBit]

@[simp] theorem parityBit_eq_false {n : ℕ} : parityBit n = false ↔ Even n := by
  simp [parityBit]

theorem parityBit_eq_decide_mod (n : ℕ) : parityBit n = decide (n % 2 = 1) := by
  simp [parityBit, Nat.odd_iff]

theorem acceleratedStep_of_even {n : ℕ} (h : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, h]

theorem acceleratedStep_of_odd {n : ℕ} (h : Odd n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  have hn : ¬Even n := Nat.not_even_iff_odd.mpr h
  simp [acceleratedStep, hn]

/-- End extension by the parity of the last input. -/
theorem parityWord_succ (n k : ℕ) :
    parityWord n (k + 1) = parityWord n k ++ [parityVector n k] := by
  simpa [parityWord, List.concat_eq_append] using
    (List.ofFn_succ' (fun j : Fin (k + 1) => parityVector n j.val))

/-- Head/tail decomposition after one accelerated step. -/
theorem parityWord_succ_cons (n k : ℕ) :
    parityWord n (k + 1) = parityBit n :: parityWord (acceleratedStep n) k := by
  simp [parityWord, parityVector, List.ofFn_succ, acceleratedOrbit_succ_apply]

@[simp] theorem parityWord_get (n k : ℕ) (j : Fin (parityWord n k).length) :
    (parityWord n k).get j = parityVector n j.val := by
  rw [List.get_eq_getElem]
  simp [parityWord]

/-- Equality of words is equality of their finitely many chronological bits. -/
theorem parityWord_eq_iff (n m k : ℕ) :
    parityWord n k = parityWord m k ↔
      ∀ j : Fin k, parityVector n j.val = parityVector m j.val := by
  unfold parityWord
  rw [List.ofFn_inj]
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

/-- Time-additivity of chronological words. -/
theorem parityWord_add (n j k : ℕ) :
    parityWord n (j + k) = parityWord n j ++ parityWord (acceleratedOrbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, parityWord_succ, ih, parityWord_succ]
      have hbit : parityVector n (j + k) = parityVector (acceleratedOrbit n j) k := by
        unfold parityVector
        rw [acceleratedOrbit_add]
      rw [hbit, List.append_assoc]

@[simp] theorem cycleOdds_succ (n k : ℕ) :
    cycleOdds n (k + 1) = cycleOdds n k +
      if Even (acceleratedOrbit n k) then 0 else 1 := rfl

/-- The odd count is exactly the number of `true` entries in the word. -/
theorem cycleOdds_eq_count_true (n k : ℕ) :
    cycleOdds n k = (parityWord n k).count true := by
  induction k with
  | zero => simp [cycleOdds, parityWord]
  | succ k ih =>
      rw [cycleOdds_succ, parityWord_succ, List.count_append]
      by_cases h : Even (acceleratedOrbit n k)
      · have hn : ¬Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr h
        simp [ih, parityVector, parityBit, h, hn]
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        simp [ih, parityVector, parityBit, h, ho]

theorem cycleOdds_add_count_false (n k : ℕ) :
    cycleOdds n k + (parityWord n k).count false = k := by
  rw [cycleOdds_eq_count_true]
  have h := List.count_true_add_count_false (parityWord n k)
  rw [parityWord_length n k] at h
  exact h

theorem count_false_parityWord (n k : ℕ) :
    (parityWord n k).count false = k - cycleOdds n k := by
  have h := cycleOdds_add_count_false n k
  omega

theorem cycleOdds_le (n k : ℕ) : cycleOdds n k ≤ k := by
  have h := cycleOdds_add_count_false n k
  omega

theorem cycleOdds_add (n j k : ℕ) :
    cycleOdds n (j + k) = cycleOdds n j + cycleOdds (acceleratedOrbit n j) k := by
  simp only [cycleOdds_eq_count_true, parityWord_add, List.count_append]

/-- Odd-count recursion in the head/tail orientation. -/
theorem cycleOdds_succ_apply (n k : ℕ) :
    cycleOdds n (k + 1) = (if Odd n then 1 else 0) + cycleOdds (acceleratedStep n) k := by
  simp only [cycleOdds_eq_count_true, parityWord_succ_cons, List.count_cons]
  by_cases h : Odd n <;> simp [parityBit, h, Nat.add_comm]

/-- An odd prefix step is visible exactly when the odd count is positive. -/
theorem cycleOdds_pos_iff (n k : ℕ) :
    0 < cycleOdds n k ↔ ∃ j < k, Odd (acceleratedOrbit n j) := by
  induction k with
  | zero => simp [cycleOdds]
  | succ k ih =>
      constructor
      · intro hk
        rw [cycleOdds_succ] at hk
        by_cases h : Even (acceleratedOrbit n k)
        · have hprev : 0 < cycleOdds n k := by simpa [h] using hk
          obtain ⟨j, hj, hodd⟩ := ih.mp hprev
          exact ⟨j, hj.trans (Nat.lt_succ_self k), hodd⟩
        · exact ⟨k, Nat.lt_succ_self k, Nat.not_even_iff_odd.mp h⟩
      · rintro ⟨j, hj, hodd⟩
        rw [cycleOdds_succ]
        by_cases h : Even (acceleratedOrbit n k)
        · have hne : j ≠ k := by
            intro hje
            subst j
            exact (Nat.not_even_iff_odd.mpr hodd) h
          have hjk : j < k := by omega
          have hprev : 0 < cycleOdds n k := ih.mpr ⟨j, hjk, hodd⟩
          simpa [h] using hprev
        · simp [h]

theorem true_mem_parityWord_iff (n k : ℕ) :
    true ∈ parityWord n k ↔ ∃ j < k, Odd (acceleratedOrbit n j) := by
  rw [← cycleOdds_pos_iff, cycleOdds_eq_count_true]
  exact List.count_pos_iff.symm

theorem cycleOdds_eq_zero_iff (n k : ℕ) :
    cycleOdds n k = 0 ↔ ∀ j < k, Even (acceleratedOrbit n j) := by
  constructor
  · intro h j hj
    apply Nat.not_odd_iff_even.mp
    intro hodd
    have hp : 0 < cycleOdds n k := (cycleOdds_pos_iff n k).mpr ⟨j, hj, hodd⟩
    omega
  · intro h
    by_contra hn
    have hp : 0 < cycleOdds n k := Nat.pos_of_ne_zero hn
    obtain ⟨j, hj, hodd⟩ := (cycleOdds_pos_iff n k).mp hp
    exact (Nat.not_even_iff_odd.mpr hodd) (h j hj)

/-- Exact division-free step equations for affine induction. -/
theorem two_mul_acceleratedStep_of_even {n : ℕ} (h : Even n) :
    2 * acceleratedStep n = n := by
  rw [acceleratedStep_of_even h]
  exact Nat.two_mul_div_two_of_even h

theorem two_mul_acceleratedStep_of_odd {n : ℕ} (h : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  have hn : ¬Even n := Nat.not_even_iff_odd.mpr h
  have hmod : n % 2 ≠ 0 := fun hm => hn (Nat.even_iff.mpr hm)
  have hdiv : 2 ∣ 3 * n + 1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    omega
  simp only [acceleratedStep, hn, ↓reduceIte]
  exact Nat.mul_div_cancel' hdiv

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

/-- A return at time `k` makes every translate by `k` stationary. -/
theorem acceleratedOrbit_add_eq_of_cycle {n k : ℕ}
    (h : acceleratedOrbit n k = n) (j : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit n j := by
  rw [Nat.add_comm, acceleratedOrbit_add, h]

/-- Iterating a return gives periodicity on every arithmetic progression. -/
theorem acceleratedOrbit_add_mul_of_cycle {n k : ℕ}
    (h : acceleratedOrbit n k = n) (j q : ℕ) :
    acceleratedOrbit n (j + q * k) = acceleratedOrbit n j := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, acceleratedOrbit_add, ih,
        ← acceleratedOrbit_add, acceleratedOrbit_add_eq_of_cycle h]

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  simp [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

end CollatzNonDescentRigidity
