/-! Generic conditional Lyapunov closure and exact regularized even steps.
Integrated from m4's independently checked direction-D component. -/

namespace CollatzIslandCompensation

/-- One ordinary Collatz step. -/
def standardStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/-- The ordinary orbit, based at time zero. -/
def standardOrbit (n m : ℕ) : ℕ := standardStep^[m] n

/-- Finite accelerated convergence to one. -/
def AcceleratedConverges (n : ℕ) : Prop := ∃ k : ℕ, acceleratedOrbit n k = 1

/-- Finite standard convergence to one. -/
def StandardConverges (n : ℕ) : Prop := ∃ m : ℕ, standardOrbit n m = 1

/-- Reachability in finitely many ordinary steps. -/
def StandardReaches (n m : ℕ) : Prop := ∃ k : ℕ, standardOrbit n k = m

/-- The accelerated Collatz conjecture on positive inputs. -/
def AcceleratedCollatzConjecture : Prop := ∀ n : ℕ, 1 ≤ n → AcceleratedConverges n

/-- The standard Collatz conjecture on positive inputs. -/
def StandardCollatzConjecture : Prop := ∀ n : ℕ, 1 ≤ n → StandardConverges n

/-- A global positive-time drop of an arbitrary natural-valued potential.
The time bound is part of the premise, although it is not needed for the
well-founded potential induction. -/
def BoundedPotentialDrop (Φ : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ,
    1 ≤ k ∧ k ≤ c * Nat.size n ∧ Φ (acceleratedOrbit n k) < Φ n

/-- An explicitly existential global drift interface for a potential `Φ`. -/
def PotentialDriftHypothesis (Φ : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ BoundedPotentialDrop Φ c

/-- The same interface specialized to the regularized potential. -/
def RegularizedPotentialDriftHypothesis (w : ℕ) : Prop :=
  PotentialDriftHypothesis (regPotential w)

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

@[simp] theorem standardOrbit_zero (n : ℕ) : standardOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem acceleratedOrbit_add (n k l : ℕ) :
    acceleratedOrbit n (k + l) = acceleratedOrbit (acceleratedOrbit n k) l := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep l k n

theorem standardOrbit_add (n k l : ℕ) :
    standardOrbit n (k + l) = standardOrbit (standardOrbit n k) l := by
  simpa only [standardOrbit, Nat.add_comm] using
    Function.iterate_add_apply standardStep l k n

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Positivity is preserved by an accelerated step. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with heven
  · have hdvd : 2 ∣ n := by
      rcases heven with ⟨r, hr⟩
      exact ⟨r, by omega⟩
    exact Nat.div_pos (Nat.le_of_dvd hn hdvd) (by decide)
  · exact Nat.div_pos (by omega) (by decide)

/-- Positivity is inherited by every accelerated iterate. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

theorem standardReaches_refl (n : ℕ) : StandardReaches n n := ⟨0, rfl⟩

theorem standardReaches_trans {a b c : ℕ}
    (hab : StandardReaches a b) (hbc : StandardReaches b c) :
    StandardReaches a c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hbc
  exact ⟨k + l, by rw [standardOrbit_add, hk, hl]⟩

/-- Exact one/two-standard-step simulation of one accelerated step. -/
theorem standardOrbit_acceleratedStep (n : ℕ) :
    standardOrbit n (if Even n then 1 else 2) = acceleratedStep n := by
  by_cases heven : Even n
  · simp [standardOrbit, standardStep, acceleratedStep, heven]
  · have hodd : n % 2 = 1 :=
      Nat.odd_iff.mp (Nat.not_even_iff_odd.mp heven)
    have heven' : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    simp [standardOrbit, Function.iterate_succ_apply, standardStep,
      acceleratedStep, heven, heven']

/-- The simulation uses either exactly one or exactly two ordinary steps. -/
theorem standardReaches_acceleratedStep_one_or_two (n : ℕ) :
    ∃ m : ℕ, (m = 1 ∨ m = 2) ∧ standardOrbit n m = acceleratedStep n := by
  by_cases heven : Even n
  · exact ⟨1, Or.inl rfl, by simpa [heven] using standardOrbit_acceleratedStep n⟩
  · exact ⟨2, Or.inr rfl, by simpa [heven] using standardOrbit_acceleratedStep n⟩

theorem standardReaches_acceleratedStep (n : ℕ) :
    StandardReaches n (acceleratedStep n) := by
  obtain ⟨m, _hm, hOrbit⟩ := standardReaches_acceleratedStep_one_or_two n
  exact ⟨m, hOrbit⟩

/-- Every point of the accelerated orbit occurs at an exact ordinary-orbit time. -/
theorem standardReaches_acceleratedOrbit (n : ℕ) (k : ℕ) :
    StandardReaches n (acceleratedOrbit n k) := by
  induction k with
  | zero => exact standardReaches_refl n
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact standardReaches_trans ih (standardReaches_acceleratedStep _)

/-- Accelerated convergence implies standard convergence by exact simulation. -/
theorem standardConverges_of_acceleratedConverges {n : ℕ}
    (h : AcceleratedConverges n) : StandardConverges n := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := standardReaches_acceleratedOrbit n k
  exact ⟨l, hl.trans hk⟩

/-- A global bounded drop of any natural-valued potential gives accelerated
convergence. Well-founded induction is on `Φ n`, not on the input value. -/
theorem acceleratedCollatzConjecture_of_boundedPotentialDrop
    (Φ : ℕ → ℕ) (c : ℕ) (_hc : 1 ≤ c)
    (hdrift : BoundedPotentialDrop Φ c) : AcceleratedCollatzConjecture := by
  intro n hn
  induction hp : Φ n using Nat.strong_induction_on generalizing n with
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
      have hxdrop : Φ x < p := by
        rw [← hp]
        exact hdrop
      by_cases hx1 : x = 1
      · exact ⟨k, hx1⟩
      by_cases hx2 : x = 2
      · refine ⟨k + 1, ?_⟩
        rw [acceleratedOrbit_succ]
        change acceleratedStep x = 1
        rw [hx2, acceleratedStep_two]
      obtain ⟨j, hj⟩ := ih (Φ x) hxdrop x (by omega) rfl
      refine ⟨k + j, ?_⟩
      rw [acceleratedOrbit_add]
      exact hj

/-- Standard convergence follows from the same explicitly supplied premise. -/
theorem standardCollatzConjecture_of_boundedPotentialDrop
    (Φ : ℕ → ℕ) (c : ℕ) (hc : 1 ≤ c)
    (hdrift : BoundedPotentialDrop Φ c) : StandardCollatzConjecture := by
  intro n hn
  exact standardConverges_of_acceleratedConverges
    (acceleratedCollatzConjecture_of_boundedPotentialDrop Φ c hc hdrift n hn)

/-- Both convergence formulations follow from one bounded-drop premise. -/
theorem collatzConjectures_of_boundedPotentialDrop
    (Φ : ℕ → ℕ) (c : ℕ) (hc : 1 ≤ c)
    (hdrift : BoundedPotentialDrop Φ c) :
    AcceleratedCollatzConjecture ∧ StandardCollatzConjecture :=
  ⟨acceleratedCollatzConjecture_of_boundedPotentialDrop Φ c hc hdrift,
    standardCollatzConjecture_of_boundedPotentialDrop Φ c hc hdrift⟩

/-- The existential drift interface is consumed, never inhabited here. -/
theorem acceleratedCollatzConjecture_of_potentialDrift
    (Φ : ℕ → ℕ) (h : PotentialDriftHypothesis Φ) : AcceleratedCollatzConjecture := by
  obtain ⟨c, hc, hdrift⟩ := h
  exact acceleratedCollatzConjecture_of_boundedPotentialDrop Φ c hc hdrift

theorem standardCollatzConjecture_of_potentialDrift
    (Φ : ℕ → ℕ) (h : PotentialDriftHypothesis Φ) : StandardCollatzConjecture := by
  obtain ⟨c, hc, hdrift⟩ := h
  exact standardCollatzConjecture_of_boundedPotentialDrop Φ c hc hdrift

/-- Regularized specialization; this remains fully conditional on global drift. -/
theorem collatzConjectures_of_regularizedPotentialDrift
    (w : ℕ) (h : RegularizedPotentialDriftHypothesis w) :
    AcceleratedCollatzConjecture ∧ StandardCollatzConjecture := by
  obtain ⟨c, hc, hdrift⟩ := h
  exact collatzConjectures_of_boundedPotentialDrop (regPotential w) c hc hdrift

/-! ## Exact binary even-step identities -/

@[simp] theorem popCount_zero : Nat.popCount 0 = 0 := rfl

@[simp] theorem popCount_bit (b : Bool) (n : Nat) :
    Nat.popCount (Nat.bit b n) = b.toNat + Nat.popCount n := by
  by_cases hn : n = 0
  · subst n
    cases b <;> rfl
  · rw [Nat.popCount, Nat.bits_append_bit _ _ (fun h ↦ (hn h).elim)]
    cases b <;> simp [Nat.popCount, Nat.add_comm]

/-- Appending a low bit also appends the corresponding adjacent-bit XOR. -/
theorem xor_shiftRight_one_bit (b : Bool) (n : Nat) :
    (Nat.bit b n) ^^^ ((Nat.bit b n) >>> 1) =
      Nat.bit (bne b n.bodd) (n ^^^ (n >>> 1)) := by
  induction n using Nat.binaryRec' with
  | zero => cases b <;> rfl
  | bit c n hc ih => simp

@[simp] theorem bitIslands_zero : bitIslands 0 = 0 := rfl

/-- Low-bit recurrence, also valid for noncanonical `Nat.bit false 0`. -/
theorem bitIslands_bit (b : Bool) (n : Nat) :
    bitIslands (Nat.bit b n) = (bne b n.bodd).toNat + bitIslands n := by
  unfold bitIslands
  rw [xor_shiftRight_one_bit, popCount_bit]

@[simp] theorem popCount_two_mul (n : Nat) :
    Nat.popCount (2 * n) = Nat.popCount n := by
  simpa using popCount_bit false n

/-- Doubling adds an island transition exactly when the old low bit was one. -/
theorem bitIslands_two_mul (n : Nat) :
    bitIslands (2 * n) = n.bodd.toNat + bitIslands n := by
  simpa using bitIslands_bit false n

@[simp] theorem size_two_mul {n : Nat} (hn : n ≠ 0) :
    Nat.size (2 * n) = Nat.size n + 1 := by
  have h : Nat.bit false n ≠ 0 := by simpa using hn
  simpa [Nat.bit_val] using Nat.size_bit h

/-- Exact doubling law for the regularized potential. -/
theorem regPotential_two_mul (w n : Nat) (hn : n ≠ 0) :
    regPotential w n + w + n % 2 = regPotential w (2 * n) := by
  unfold regPotential
  rw [size_two_mul hn, popCount_two_mul, bitIslands_two_mul,
    Nat.mod_two_of_bodd, Nat.mul_add, Nat.mul_one]
  omega

/-- Exact halving law. Nonzeroness of the quotient is necessary since
`Nat.size 0 = 0`; the final term is the quotient's low bit. -/
theorem regPotential_div_two {w n : Nat} (hn : Even n) (hq : n / 2 ≠ 0) :
    regPotential w (n / 2) + w + (n / 2) % 2 = regPotential w n := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hn
  simpa using regPotential_two_mul w m (by simpa using hq)

/-- The accelerated even step is exactly halving. -/
theorem acceleratedStep_of_even {n : Nat} (hn : Even n) : acceleratedStep n = n / 2 := by
  simp [acceleratedStep, hn]

/-- Exact regularized recurrence for a positive accelerated even step. -/
theorem regPotential_acceleratedStep_even {w n : Nat}
    (hn : Even n) (hq : n / 2 ≠ 0) :
    regPotential w (acceleratedStep n) + w + (acceleratedStep n) % 2 =
      regPotential w n := by
  rw [acceleratedStep_of_even hn]
  exact regPotential_div_two hn hq

/-- The exact even-step drop is either `w` or `w + 1`, according to parity. -/
theorem regPotential_acceleratedStep_even_drop_cases {w n : Nat}
    (hn : Even n) (hq : n / 2 ≠ 0) :
    regPotential w (acceleratedStep n) + w = regPotential w n ∨
      regPotential w (acceleratedStep n) + (w + 1) = regPotential w n := by
  have h := regPotential_acceleratedStep_even (w := w) (n := n) hn hq
  have hmod : (acceleratedStep n) % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

/-- The requested weaker consequence is valid for `w ≥ 3`: the drop is at
least `w - 1 ≥ 2`. This is an inequality, not an exact `w - 1` identity. -/
theorem regPotential_acceleratedStep_even_drop_at_least {w n : Nat}
    (hw : 3 ≤ w) (hn : Even n) (hq : n / 2 ≠ 0) :
    2 ≤ w - 1 ∧
      regPotential w (acceleratedStep n) + (w - 1) ≤ regPotential w n := by
  have h := regPotential_acceleratedStep_even (w := w) (n := n) hn hq
  constructor <;> omega

/-- In particular, a positive even step lowers `regPotential w` by at least two. -/
theorem regPotential_acceleratedStep_even_drop_two {w n : Nat}
    (hw : 3 ≤ w) (hn : Even n) (hq : n / 2 ≠ 0) :
    regPotential w (acceleratedStep n) + 2 ≤ regPotential w n := by
  obtain ⟨hw', hdrop⟩ := regPotential_acceleratedStep_even_drop_at_least hw hn hq
  omega

/-- The literal uncorrected exact `w - 1` even-step law. -/
def RequestedRegularizedEvenDrop (w : ℕ) : Prop :=
  ∀ n : ℕ, Even n → n / 2 ≠ 0 →
    regPotential w n = regPotential w (n / 2) + (w - 1)

/-- At `w = 3`, `n = 4`, the actual drop is `w = 3`, not `w - 1 = 2`. -/
theorem requestedRegularizedEvenDrop_refuted : ¬ RequestedRegularizedEvenDrop 3 := by
  intro h
  have hfour := h 4 (by decide) (by decide)
  have hfalse : regPotential 3 4 ≠ regPotential 3 (4 / 2) + (3 - 1) := by decide
  exact hfalse hfour

/-- The nonzero-quotient premise cannot be dropped: at `w = 3`, `n = 0`
the displayed corrected identity would claim `0 + 3 + 0 = 0`. -/
theorem regPotential_div_two_zero_counterexample :
    Even 0 ∧ 0 / 2 = 0 ∧
      regPotential 3 (0 / 2) + 3 + (0 / 2) % 2 ≠ regPotential 3 0 := by
  decide

/-- Concrete values at `n = 2`: parity one gives actual drop `w + 1 = 4`. -/
theorem regPotential_even_counterexample_values :
    regPotential 3 4 = 13 ∧ regPotential 3 2 = 10 ∧
      regPotential 3 1 = 6 ∧ regPotential 3 0 = 0 := by
  decide


end CollatzIslandCompensation
