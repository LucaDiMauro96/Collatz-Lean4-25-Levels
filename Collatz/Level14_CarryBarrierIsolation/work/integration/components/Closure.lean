import Mathlib

set_option warningAsError true

namespace CollatzCarryBarrier

/-- One accelerated Collatz step.  An odd step includes the division by two
which follows `3 * n + 1`; an even step is one division by two. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The `k`-th point of the accelerated orbit. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ :=
  acceleratedStep^[k] n

/-- The unaccelerated (standard) Collatz map. -/
def standardStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/-- The `k`-th point of the standard orbit. -/
def standardOrbit (n : ℕ) (k : ℕ) : ℕ :=
  standardStep^[k] n

/-- Convergence means hitting `1` at a finite, explicitly witnessed time. -/
def AcceleratedConverges (n : ℕ) : Prop :=
  ∃ k : ℕ, acceleratedOrbit n k = 1

/-- Standard convergence, again defined by hitting `1`, not by an arbitrary
cycle or by a scalar drift condition. -/
def StandardConverges (n : ℕ) : Prop :=
  ∃ k : ℕ, standardOrbit n k = 1

/-- Reachability in finitely many standard steps. -/
def StandardReaches (n m : ℕ) : Prop :=
  ∃ k : ℕ, standardOrbit n k = m

/-- The accelerated conjecture is stated only for positive inputs. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → AcceleratedConverges n

/-- The standard conjecture is stated independently, for positive inputs. -/
def StandardCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → StandardConverges n

/-- The exact bounded negative-drift interface used for conditional closure.
No part of this definition is asserted as a theorem. -/
def UniformNegativeDrift (potential : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 * Nat.size n ∧
      potential (acceleratedOrbit n k) < potential n

lemma acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := by
  rfl

lemma acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

lemma acceleratedOrbit_add (n : ℕ) (k l : ℕ) :
    acceleratedOrbit n (k + l) =
      acceleratedOrbit (acceleratedOrbit n k) l := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep l k n

lemma standardOrbit_zero (n : ℕ) : standardOrbit n 0 = n := by
  rfl

lemma standardOrbit_add (n : ℕ) (k l : ℕ) :
    standardOrbit n (k + l) = standardOrbit (standardOrbit n k) l := by
  simpa only [standardOrbit, Nat.add_comm] using
    Function.iterate_add_apply standardStep l k n

lemma acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with heven
  · have hdvd : 2 ∣ n := by
      rcases heven with ⟨r, hr⟩
      exact ⟨r, by omega⟩
    exact Nat.div_pos (Nat.le_of_dvd hn hdvd) (by decide)
  · exact Nat.div_pos (by omega) (by decide)

lemma acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

lemma standardReaches_refl (n : ℕ) : StandardReaches n n := by
  exact ⟨0, rfl⟩

lemma standardReaches_trans {a b c : ℕ}
    (hab : StandardReaches a b) (hbc : StandardReaches b c) :
    StandardReaches a c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hbc
  exact ⟨k + l, by rw [standardOrbit_add, hk, hl]⟩

/-- Every accelerated step is reachable by one standard step in the even
case and by two standard steps in the odd case. -/
lemma standardReaches_acceleratedStep (n : ℕ) :
    StandardReaches n (acceleratedStep n) := by
  by_cases heven : Even n
  · exact ⟨1, by simp [standardOrbit, standardStep, acceleratedStep, heven]⟩
  · have hodd : n % 2 = 1 :=
      Nat.odd_iff.mp (Nat.not_even_iff_odd.mp heven)
    have heven' : Even (3 * n + 1) :=
      Nat.even_iff.mpr (by omega)
    exact ⟨2, by
      simp [standardOrbit, Function.iterate_succ_apply, standardStep,
        acceleratedStep, heven, heven']⟩

/-- The standard orbit reaches every point of the accelerated orbit. -/
lemma standardReaches_acceleratedOrbit (n : ℕ) (k : ℕ) :
    StandardReaches n (acceleratedOrbit n k) := by
  induction k with
  | zero => exact standardReaches_refl n
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact standardReaches_trans ih (standardReaches_acceleratedStep _)

/-- Accelerated convergence implies standard convergence by exact orbit
simulation; no drift hypothesis is involved in this implication. -/
theorem standardConverges_of_acceleratedConverges {n : ℕ}
    (h : AcceleratedConverges n) : StandardConverges n := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := standardReaches_acceleratedOrbit n k
  exact ⟨l, hl.trans hk⟩

/-- Bounded uniform negative drift of a natural-valued potential gives
accelerated convergence on every positive input.  The proof is well-founded
induction on the potential, with explicit base cases `n = 1` and `n = 2`. -/
theorem acceleratedCollatzConjecture_of_uniformNegativeDrift
    (potential : ℕ → ℕ) (hdrift : UniformNegativeDrift potential) :
    AcceleratedCollatzConjecture := by
  suffices h : ∀ q n : ℕ, potential n = q → 1 ≤ n → AcceleratedConverges n by
    intro n hn
    exact h (potential n) n rfl hn
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
      intro n hpotential hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      by_cases hn2 : n = 2
      · subst n
        exact ⟨1, by norm_num [acceleratedOrbit, acceleratedStep]⟩
      have hn3 : 3 ≤ n := by omega
      obtain ⟨k, hk, _hkbound, hdecrease⟩ := hdrift n hn3
      have horbit_pos : 0 < acceleratedOrbit n k := acceleratedOrbit_pos hn k
      obtain ⟨l, hl⟩ :=
        ih (potential (acceleratedOrbit n k)) (by omega)
          (acceleratedOrbit n k) rfl horbit_pos
      exact ⟨k + l, by rw [acceleratedOrbit_add, hl]⟩

/-- Conditional closure for both formulations.  In particular, this theorem
does not prove either Collatz conjecture without the explicit drift premise. -/
theorem collatzConjectures_of_uniformNegativeDrift
    (potential : ℕ → ℕ) (hdrift : UniformNegativeDrift potential) :
    AcceleratedCollatzConjecture ∧ StandardCollatzConjecture := by
  have haccelerated := acceleratedCollatzConjecture_of_uniformNegativeDrift
    potential hdrift
  refine ⟨haccelerated, ?_⟩
  intro n hn
  exact standardConverges_of_acceleratedConverges (haccelerated n hn)

end CollatzCarryBarrier

#print axioms CollatzCarryBarrier.standardConverges_of_acceleratedConverges
#print axioms CollatzCarryBarrier.acceleratedCollatzConjecture_of_uniformNegativeDrift
#print axioms CollatzCarryBarrier.collatzConjectures_of_uniformNegativeDrift
