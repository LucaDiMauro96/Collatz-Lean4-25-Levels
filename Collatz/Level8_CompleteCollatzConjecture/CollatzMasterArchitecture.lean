import Mathlib

/-!
# Level 8: master Collatz architecture

This module assembles proof terms from the autonomous earlier levels and adds
exact standard/accelerated equivalences, master structural equivalences, an
explicit conditional diophantine-descent closure, and a kernel-instantiated
hierarchy record.  No open principle is inhabited and no unconditional
Collatz theorem is asserted.
-/

set_option warningAsError true


/-!
# Collatz: finite symbolic dynamics, Euler estimates and Bernoulli frequencies

This standalone module collects the *proved* Level 1 infrastructure in pure
Lean/Mathlib.  It makes no global Collatz claim.  Every theorem uses only the
ordinary logical axioms reported by `#print axioms`; there are no custom axioms,
unfinished proof holes, or decision procedures outside Lean's trusted kernel.

The final section isolates two hypotheses which the brief does not prove:
actual Lyapunov descent and Diophantine finite-prefix rigidity.  In particular,
a coefficient inequality `3^S < 2^N` is not silently identified with actual
Collatz descent.
-/


namespace CollatzDeltaErgodic

/-!
# A small, standalone foundation for accelerated Collatz dynamics

This file deliberately proves only unconditional elementary facts.  In particular,
no global Collatz assertion is made.  The Cesàro and boundedness definitions are
provided so that more advanced results can use precisely the same conventions.
-/


/-- The ordinary Collatz map on the natural numbers. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Terras--Lagarias accelerated map: an odd step is immediately halved. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The accelerated orbit, with `acceleratedOrbit n 0 = n`. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The infinite accelerated parity vector. -/
def parityVector (n : ℕ) : ℕ → Bool := fun k => oddBit (acceleratedOrbit n k)

/-- The unilateral shift on Boolean sequences. -/
def shift (ω : ℕ → Bool) : ℕ → Bool := fun k => ω (k + 1)

/-- Number of odd terms among the first `N` accelerated iterates. -/
def oddCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if parityVector n k = true then 1 else 0

/-- The finite Cesàro mean of the accelerated parity observable. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The critical exponent, written with real powers in mind. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- The accelerated orbit has an explicit finite bound. -/
def OrbitBounded (n : ℕ) : Prop := ∃ B : ℕ, ∀ k : ℕ, acceleratedOrbit n k ≤ B

/-- The accelerated orbit reaches the trivial cycle. -/
def ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, acceleratedOrbit n k = 1

@[simp] theorem oddBit_eq_true (n : ℕ) : oddBit n = true ↔ n % 2 = 1 := by
  simp [oddBit]

@[simp] theorem oddBit_zero : oddBit 0 = false := by decide

@[simp] theorem oddBit_one : oddBit 1 = true := by decide

theorem collatzStep_of_even {n : ℕ} (h : n % 2 = 0) :
    collatzStep n = n / 2 := by
  simp [collatzStep, h]

theorem collatzStep_of_odd {n : ℕ} (h : n % 2 = 1) :
    collatzStep n = 3 * n + 1 := by
  simp [collatzStep, h]

theorem acceleratedStep_of_even {n : ℕ} (h : n % 2 = 0) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, h]

theorem acceleratedStep_of_odd {n : ℕ} (h : n % 2 = 1) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  simp [acceleratedStep, h]

/-- On even input the classical and accelerated steps agree. -/
theorem collatzStep_eq_acceleratedStep_of_even {n : ℕ} (h : n % 2 = 0) :
    collatzStep n = acceleratedStep n := by
  simp [collatzStep, acceleratedStep, h]

/-- On odd input one classical odd step is twice the accelerated step. -/
theorem collatzStep_eq_two_mul_acceleratedStep_of_odd {n : ℕ} (h : n % 2 = 1) :
    collatzStep n = 2 * acceleratedStep n := by
  rw [collatzStep_of_odd h, acceleratedStep_of_odd h]
  omega

/-- Two classical steps implement one accelerated step when the input is odd. -/
theorem collatzStep_collatzStep_of_odd {n : ℕ} (h : n % 2 = 1) :
    collatzStep (collatzStep n) = acceleratedStep n := by
  rw [collatzStep_of_odd h]
  have heven : (3 * n + 1) % 2 = 0 := by omega
  rw [collatzStep_of_even heven, acceleratedStep_of_odd h]

theorem collatzStep_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  by_cases h : n % 2 = 0
  · rw [collatzStep_of_even h]
    omega
  · have ho : n % 2 = 1 := by omega
    rw [collatzStep_of_odd ho]
    omega

theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : n % 2 = 0
  · rw [acceleratedStep_of_even h]
    omega
  · have ho : n % 2 = 1 := by omega
    rw [acceleratedStep_of_odd ho]
    omega

/-- The elementary one-step estimate from the brief, over natural numbers. -/
theorem acceleratedStep_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    acceleratedStep n ≤ 2 * n := by
  by_cases h : n % 2 = 0
  · rw [acceleratedStep_of_even h]
    omega
  · have ho : n % 2 = 1 := by omega
    rw [acceleratedStep_of_odd ho]
    omega

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

/-- Peel an application of the step off the end of an orbit. -/
theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Peel an application of the step off the beginning of an orbit. -/
theorem acceleratedOrbit_succ' (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

/-- Additivity of orbit time. -/
theorem acceleratedOrbit_add (n : ℕ) (m k : ℕ) :
    acceleratedOrbit n (m + k) = acceleratedOrbit (acceleratedOrbit n m) k := by
  simpa [acceleratedOrbit, Nat.add_comm] using
    (Function.iterate_add_apply acceleratedStep k m n)

theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [show k + 1 = k + 1 by rfl, acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- The shift--orbit commutation identity is definitional up to iterate additivity. -/
theorem shift_parityVector (n : ℕ) :
    shift (parityVector n) = parityVector (acceleratedStep n) := by
  funext k
  exact congrArg oddBit (Function.iterate_succ_apply acceleratedStep k n)

@[simp] theorem oddCount_zero (n : ℕ) : oddCount n 0 = 0 := by
  simp [oddCount]

theorem oddCount_succ (n : ℕ) (N : ℕ) :
    oddCount n (N + 1) = oddCount n N +
      (if parityVector n N = true then 1 else 0) := by
  unfold oddCount
  rw [Finset.sum_range_succ]

theorem oddCount_le_length (n : ℕ) (N : ℕ) : oddCount n N ≤ N := by
  unfold oddCount
  calc
    (∑ k ∈ Finset.range N, if parityVector n k = true then 1 else 0) ≤
        ∑ _k ∈ Finset.range N, 1 := by
      apply Finset.sum_le_sum
      intro k hk
      split <;> omega
    _ = N := by simp

@[simp] theorem cesaroMean_zero (n : ℕ) : cesaroMean n 0 = 0 := by
  simp [cesaroMean]

theorem cesaroMean_nonneg (n : ℕ) (N : ℕ) : 0 ≤ cesaroMean n N := by
  unfold cesaroMean
  positivity

theorem cesaroMean_le_one (n : ℕ) (N : ℕ) : cesaroMean n N ≤ 1 := by
  by_cases hN : N = 0
  · simp [hN]
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [cesaroMean, div_le_one₀ hNpos]
    exact_mod_cast oddCount_le_length n N

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem thetaCrit_pos : 0 < thetaCrit := by
  exact div_pos log_two_pos log_three_pos

theorem thetaCrit_lt_one : thetaCrit < 1 := by
  rw [thetaCrit, div_lt_one log_three_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem thetaCrit_mem_Ioo : thetaCrit ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨thetaCrit_pos, thetaCrit_lt_one⟩

/-- The defining identity of the critical exponent. -/
theorem three_rpow_thetaCrit : (3 : ℝ) ^ thetaCrit = 2 := by
  calc
    (3 : ℝ) ^ thetaCrit = Real.exp (Real.log 3 * thetaCrit) :=
      Real.rpow_def_of_pos (by norm_num) thetaCrit
    _ = Real.exp (Real.log 2) := by
      congr 1
      simp only [thetaCrit]
      field_simp [ne_of_gt log_three_pos]
    _ = 2 := Real.exp_log (by norm_num)

/-- The numerical comparison in the brief is true: `log 4 > log 3` proves it. -/
theorem half_lt_thetaCrit : (1 / 2 : ℝ) < thetaCrit := by
  have h34 : Real.log 3 < Real.log 4 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    calc
      Real.log 4 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
      _ = (2 : ℕ) * Real.log 2 := Real.log_pow 2 2
      _ = 2 * Real.log 2 := by norm_num
  rw [thetaCrit, lt_div_iff₀ log_three_pos]
  rw [h4] at h34
  linarith

@[simp] theorem collatzStep_one : collatzStep 1 = 4 := by
  norm_num [collatzStep]

@[simp] theorem collatzStep_four : collatzStep 4 = 2 := by
  norm_num [collatzStep]

@[simp] theorem collatzStep_two : collatzStep 2 = 1 := by
  norm_num [collatzStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- The accelerated trivial cycle has period two. -/
theorem acceleratedOrbit_one_add_two (k : ℕ) :
    acceleratedOrbit 1 (k + 2) = acceleratedOrbit 1 k := by
  induction k with
  | zero => norm_num [acceleratedOrbit_succ]
  | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, acceleratedOrbit_succ, ih]
      exact (acceleratedOrbit_succ 1 k).symm

/-- Every point of the accelerated trivial cycle is at most `2`. -/
theorem acceleratedOrbit_one_le_two (k : ℕ) : acceleratedOrbit 1 k ≤ 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      match k with
      | 0 => simp
      | 1 => norm_num [acceleratedOrbit_succ]
      | k + 2 =>
          rw [acceleratedOrbit_one_add_two]
          exact ih k (by omega)

/-- A finite prefix has a (very simple) uniform upper bound. -/
theorem exists_prefix_bound (n k : ℕ) :
    ∃ B : ℕ, ∀ j : ℕ, j < k → acceleratedOrbit n j ≤ B := by
  refine ⟨∑ j ∈ Finset.range k, acceleratedOrbit n j, ?_⟩
  intro j hj
  exact Finset.single_le_sum (fun i hi => Nat.zero_le (acceleratedOrbit n i))
    (Finset.mem_range.mpr hj)

/-- Reaching `1` is sufficient for boundedness; no unproved cycle exclusion is used. -/
theorem orbitBounded_of_reachesOne {n : ℕ} (h : ReachesOne n) : OrbitBounded n := by
  rcases h with ⟨k, hk⟩
  rcases exists_prefix_bound n k with ⟨B, hB⟩
  refine ⟨max B 2, ?_⟩
  intro j
  by_cases hj : j < k
  · exact (hB j hj).trans (le_max_left B 2)
  · have hjk : j = k + (j - k) := by omega
    have hiter : acceleratedOrbit n j = acceleratedOrbit 1 (j - k) := by
      calc
        acceleratedOrbit n j = acceleratedOrbit n (k + (j - k)) := congrArg _ hjk
        _ = acceleratedOrbit (acceleratedOrbit n k) (j - k) :=
          acceleratedOrbit_add n k (j - k)
        _ = acceleratedOrbit 1 (j - k) := by rw [hk]
    rw [hiter]
    exact (acceleratedOrbit_one_le_two (j - k)).trans (le_max_right B 2)

theorem reachesOne_one : ReachesOne 1 := ⟨0, rfl⟩

theorem reachesOne_two : ReachesOne 2 := by
  refine ⟨1, ?_⟩
  norm_num [acceleratedOrbit_succ]

theorem reachesOne_four : ReachesOne 4 := by
  refine ⟨2, ?_⟩
  norm_num [acceleratedOrbit_succ, acceleratedStep]

theorem orbitBounded_one : OrbitBounded 1 := orbitBounded_of_reachesOne reachesOne_one

theorem orbitBounded_two : OrbitBounded 2 := orbitBounded_of_reachesOne reachesOne_two

theorem orbitBounded_four : OrbitBounded 4 := orbitBounded_of_reachesOne reachesOne_four

/-!
# Finite accelerated-Collatz parity vectors

This file proves the finite Terras encoding: the first `k` parity bits of the
accelerated Collatz orbit determine and are determined by the residue modulo
`2^k`.  No Collatz convergence assertion is used or proved.
-/


/-- The first `k` bits of the accelerated parity vector. -/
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

/-- Exactly one integer in `0, ..., 2^k-1` realizes a prescribed binary word. -/
lemma card_range_parityPrefix_eq (k : ℕ) (w : Fin k → Bool) :
    ((Finset.range (2 ^ k)).filter (fun n => parityPrefix k n = w)).card = 1 := by
  classical
  obtain ⟨n, hn, hunique⟩ := exists_unique_parityPrefix k w
  rw [Finset.card_eq_one]
  refine ⟨n.val, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · intro hm
    have hmn : (⟨m, hm.1⟩ : Fin (2 ^ k)) = n := hunique _ hm.2
    exact congrArg Fin.val hmn
  · intro h
    subst m
    exact ⟨n.isLt, hn⟩


/-- Under the uniform choice from `0, ..., 2^k-1`, each length-`k` parity
word has exact probability `(1/2)^k`. -/
lemma uniform_parityPrefix_probability (k : ℕ) (w : Fin k → Bool) :
    (((Finset.range (2 ^ k)).filter
      (fun n => parityPrefix k n = w)).card : ℚ) / (2 ^ k : ℕ) =
      (1 / 2 : ℚ) ^ k := by
  rw [card_range_parityPrefix_eq]
  norm_num [div_pow]

/-!
# Finite Lyapunov estimates for accelerated Collatz

This file proves finite, unconditional estimates.  It does not assert the
Collatz conjecture, and it does not infer a finite cycle from a finite
`liminf`.  The correction sum in `log_iterate_sub_log_le` is the one in the
brief (over every time index).  The sharper `log_iterate_le_two_count` uses
only the odd-step correction and yields a fully checked finite descent test.
-/


open Function Finset
open scoped BigOperators

/-- The natural-number odd indicator used in the finite odd count. -/
def oddIndicatorNat (n : ℕ) : ℕ := if n % 2 = 1 then 1 else 0

/-- Number of odd entries among the first `N` accelerated iterates. -/
def oddCountLyapunov (n N : ℕ) : ℕ :=
  ∑ k ∈ range N, oddIndicatorNat (acceleratedStep^[k] n)

/-- The correction sum from the brief, including its (nonnegative) terms at
even time indices as well as odd ones. -/
noncomputable def correctionSum (n N : ℕ) : ℝ :=
  ∑ k ∈ range N, 1 / (3 * (acceleratedStep^[k] n : ℝ))

/-- Multiplicative correction at one step: `1` for an even step and
`1 + 1/(3*n)` for an odd step. -/
noncomputable def correctionFactor (n : ℕ) : ℝ :=
  if n % 2 = 1 then 1 + 1 / (3 * (n : ℝ)) else 1

/-- Product of the one-step multiplicative corrections over a finite prefix. -/
noncomputable def correctionProduct (n N : ℕ) : ℝ :=
  ∏ k ∈ range N, correctionFactor (acceleratedStep^[k] n)

/-- Only the correction terms which actually arise from odd steps. -/
noncomputable def oddCorrectionSum (n N : ℕ) : ℝ :=
  ∑ k ∈ range N, if (acceleratedStep^[k] n) % 2 = 1 then
    1 / (3 * (acceleratedStep^[k] n : ℝ)) else 0

@[simp] lemma acceleratedStep_zero : acceleratedStep 0 = 0 := by
  simp [acceleratedStep]

lemma acceleratedStep_one_le {n : ℕ} (hn : 1 ≤ n) : 1 ≤ acceleratedStep n :=
  acceleratedStep_pos hn

lemma acceleratedStep_iterate_pos {n : ℕ} (hn : 0 < n) (N : ℕ) :
    0 < acceleratedStep^[N] n := by
  induction N generalizing n with
  | zero => simpa
  | succ N ih =>
      rw [iterate_succ_apply]
      exact ih (acceleratedStep_pos hn)

lemma acceleratedStep_iterate_one_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    1 ≤ acceleratedStep^[N] n := acceleratedStep_iterate_pos hn N

lemma acceleratedStep_cast_even {n : ℕ} (h : n % 2 = 0) :
    (acceleratedStep n : ℝ) = (n : ℝ) / 2 := by
  rw [acceleratedStep, if_pos h, Nat.cast_div_charZero (show 2 ∣ n by omega)]
  norm_num

lemma acceleratedStep_cast_odd {n : ℕ} (h : n % 2 = 1) :
    (acceleratedStep n : ℝ) = (3 * (n : ℝ) + 1) / 2 := by
  have hne : ¬ n % 2 = 0 := by omega
  rw [acceleratedStep, if_neg hne,
    Nat.cast_div_charZero (show 2 ∣ 3 * n + 1 by omega)]
  push_cast
  ring

lemma acceleratedStep_even {n : ℕ} (h : n % 2 = 0) :
    acceleratedStep n = n / 2 := by simp [acceleratedStep, h]

lemma acceleratedStep_odd {n : ℕ} (h : n % 2 = 1) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  simp [acceleratedStep, show ¬ n % 2 = 0 by omega]

lemma acceleratedStep_odd_le_two_mul {n : ℕ} (hn : 1 ≤ n) (h : n % 2 = 1) :
    acceleratedStep n ≤ 2 * n := by
  rw [acceleratedStep_odd h]
  omega

/-- Exact real form of one accelerated step, with its power of three and its
multiplicative correction. -/
lemma acceleratedStep_cast_eq_factor {n : ℕ} (hn : 1 ≤ n) :
    (acceleratedStep n : ℝ) =
      (n : ℝ) * (3 : ℝ) ^ oddIndicatorNat n / 2 * correctionFactor n := by
  by_cases h : n % 2 = 0
  · have hodd : ¬ n % 2 = 1 := by omega
    rw [acceleratedStep_cast_even h]
    simp [oddIndicatorNat, correctionFactor, hodd]
  · have hodd : n % 2 = 1 := by omega
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [acceleratedStep_cast_odd hodd]
    simp [oddIndicatorNat, correctionFactor, hodd]
    field_simp

/-- Exact finite trajectory representation.  In particular, the inequality in
the brief holds with the product restricted to its odd indices, since all even
factors are definitionally `1`. -/
theorem acceleratedStep_iterate_eq_factorProduct {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    (acceleratedStep^[N] n : ℝ) =
      (n : ℝ) * (3 : ℝ) ^ oddCountLyapunov n N / (2 : ℝ) ^ N *
        correctionProduct n N := by
  induction N with
  | zero => simp [oddCountLyapunov, correctionProduct]
  | succ N ih =>
      have hN : 1 ≤ acceleratedStep^[N] n := acceleratedStep_iterate_one_le hn N
      rw [iterate_succ_apply', acceleratedStep_cast_eq_factor hN]
      simp only [oddCountLyapunov, correctionProduct, sum_range_succ, prod_range_succ,
        pow_add, pow_succ] at ih ⊢
      rw [ih]
      field_simp

/-- Exact logarithmic formula for an even accelerated step. -/
lemma log_acceleratedStep_even {n : ℕ} (hn : 1 ≤ n) (h : n % 2 = 0) :
    Real.log (acceleratedStep n : ℝ) - Real.log n = -Real.log 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [acceleratedStep_cast_even h, Real.log_div hn0 (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- The one-step logarithmic estimate, with the correction present at every
index on the right (so it is valid, although not optimal, at even steps). -/
lemma log_acceleratedStep_sub_log_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (acceleratedStep n : ℝ) - Real.log n ≤
      (oddIndicatorNat n : ℝ) * Real.log 3 - Real.log 2 +
        1 / (3 * (n : ℝ)) := by
  by_cases h : n % 2 = 0
  · have hodd : ¬ n % 2 = 1 := by omega
    rw [log_acceleratedStep_even hn h]
    simp [oddIndicatorNat, hodd]
  · have hodd : n % 2 = 1 := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hfactorPos : (0 : ℝ) < 1 + 1 / (3 * (n : ℝ)) := by positivity
    have hfactor : (3 * (n : ℝ) + 1) / 2 =
        ((n : ℝ) * (3 / 2)) * (1 + 1 / (3 * (n : ℝ))) := by
      field_simp
    rw [acceleratedStep_cast_odd hodd, hfactor]
    rw [Real.log_mul (mul_ne_zero (ne_of_gt hnR) (by norm_num))
      (ne_of_gt hfactorPos)]
    rw [Real.log_mul (ne_of_gt hnR) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    have hlog := Real.log_le_sub_one_of_pos hfactorPos
    simp [oddIndicatorNat, hodd]
    ring_nf at hlog ⊢
    linarith

/-- The sharper one-step bound: even steps subtract `log 2`, odd steps add at
most `log 2`. -/
lemma log_acceleratedStep_sub_log_le_two {n : ℕ} (hn : 1 ≤ n) :
    Real.log (acceleratedStep n : ℝ) - Real.log n ≤
      (2 * (oddIndicatorNat n : ℝ) - 1) * Real.log 2 := by
  by_cases h : n % 2 = 0
  · have hodd : ¬ n % 2 = 1 := by omega
    rw [log_acceleratedStep_even hn h]
    simp [oddIndicatorNat, hodd]
  · have hodd : n % 2 = 1 := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hacc := acceleratedStep_cast_odd hodd
    have hle : (acceleratedStep n : ℝ) ≤ 2 * n := by
      rw [hacc]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have haccPos : (0 : ℝ) < acceleratedStep n := by
      exact_mod_cast acceleratedStep_pos (show 0 < n by omega)
    have hlog := Real.log_le_log haccPos hle
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hnR)] at hlog
    simp [oddIndicatorNat, hodd]
    linarith


lemma oddCountLyapunov_cast (n N : ℕ) :
    (oddCountLyapunov n N : ℝ) =
      ∑ k ∈ range N, (oddIndicatorNat (acceleratedStep^[k] n) : ℝ) := by
  simp [oddCountLyapunov]

/-- The odd-only correction is dominated by the all-index correction sum. -/
lemma oddCorrectionSum_le_correctionSum (n N : ℕ) :
    oddCorrectionSum n N ≤ correctionSum n N := by
  unfold oddCorrectionSum correctionSum
  apply sum_le_sum
  intro k hk
  by_cases h : (acceleratedStep^[k] n) % 2 = 1
  · simp [h]
  · simp [h]

/-- The naive all-index correction is at most `N/3`; this is the estimate whose
size prevents the unaugmented `log 2 / log 3` threshold argument. -/
lemma correctionSum_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    correctionSum n N ≤ (N : ℝ) / 3 := by
  calc
    correctionSum n N ≤ ∑ _k ∈ range N, (1 / 3 : ℝ) := by
      unfold correctionSum
      apply sum_le_sum
      intro k hk
      have hk1 : (1 : ℝ) ≤ acceleratedStep^[k] n := by
        exact_mod_cast acceleratedStep_iterate_one_le hn k
      calc
        1 / (3 * (acceleratedStep^[k] n : ℝ)) ≤ 1 / (3 * (1 : ℝ)) := by gcongr
        _ = 1 / 3 := by norm_num
    _ = (N : ℝ) / 3 := by simp; ring

/-- Euler's finite logarithmic trajectory estimate, including exactly the
correction sum over all indices requested in the brief. -/
theorem log_iterate_sub_log_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    Real.log (acceleratedStep^[N] n : ℝ) - Real.log n ≤
      (oddCountLyapunov n N : ℝ) * Real.log 3 - (N : ℝ) * Real.log 2 +
        correctionSum n N := by
  induction N with
  | zero => simp [oddCountLyapunov, correctionSum]
  | succ N ih =>
      have hN : 1 ≤ acceleratedStep^[N] n := acceleratedStep_iterate_one_le hn N
      have hstep := log_acceleratedStep_sub_log_le hN
      rw [iterate_succ_apply']
      simp only [oddCountLyapunov_cast, correctionSum, sum_range_succ, Nat.cast_add,
        Nat.cast_one] at ih ⊢
      ring_nf at ih hstep ⊢
      linarith


/-- The same estimate in the literal Cesàro form of the brief. -/
theorem log_iterate_sub_log_le_cesaro {n N : ℕ} (hn : 1 ≤ n) (hN : 0 < N) :
    Real.log (acceleratedStep^[N] n : ℝ) - Real.log n ≤
      (N : ℝ) * (((oddCountLyapunov n N : ℝ) / (N : ℝ)) * Real.log 3 - Real.log 2) +
        correctionSum n N := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  calc
    Real.log (acceleratedStep^[N] n : ℝ) - Real.log n ≤
        (oddCountLyapunov n N : ℝ) * Real.log 3 - (N : ℝ) * Real.log 2 +
          correctionSum n N := log_iterate_sub_log_le hn N
    _ = (N : ℝ) * (((oddCountLyapunov n N : ℝ) / (N : ℝ)) * Real.log 3 - Real.log 2) +
          correctionSum n N := by field_simp

/-- The direct consequence of the brief's all-index estimate and the naive
`N/3` correction bound. -/
theorem log_iterate_sub_log_le_coarse {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    Real.log (acceleratedStep^[N] n : ℝ) - Real.log n ≤
      (oddCountLyapunov n N : ℝ) * Real.log 3 +
        (N : ℝ) * (1 / 3 - Real.log 2) := by
  calc
    Real.log (acceleratedStep^[N] n : ℝ) - Real.log n ≤
        (oddCountLyapunov n N : ℝ) * Real.log 3 - (N : ℝ) * Real.log 2 +
          correctionSum n N := log_iterate_sub_log_le hn N
    _ ≤ (oddCountLyapunov n N : ℝ) * Real.log 3 - (N : ℝ) * Real.log 2 +
          (N : ℝ) / 3 := by linarith [correctionSum_le hn N]
    _ = (oddCountLyapunov n N : ℝ) * Real.log 3 +
          (N : ℝ) * (1 / 3 - Real.log 2) := by ring

/-- A sufficient descent condition obtained using only the brief's coarse
correction estimate.  The strict negativity is essential; no claim is made at
the unaugmented threshold `log 2 / log 3`. -/
theorem acceleratedStep_iterate_lt_of_oddCountLyapunov_le_of_negative_coarse_slope
    {n N : ℕ} (hn : 1 ≤ n) {c : ℝ} (hN : 0 < N)
    (hc : c * Real.log 3 - Real.log 2 + 1 / 3 < 0)
    (hcount : (oddCountLyapunov n N : ℝ) ≤ c * (N : ℝ)) :
    acceleratedStep^[N] n < n := by
  have hlog3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num)).le
  have hmul := mul_le_mul_of_nonneg_right hcount hlog3
  have hbound := log_iterate_sub_log_le_coarse hn N
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hneg : (c * Real.log 3 - Real.log 2 + 1 / 3) * (N : ℝ) < 0 :=
    mul_neg_of_neg_of_pos hc hNR
  have hmain : Real.log (acceleratedStep^[N] n : ℝ) - Real.log n ≤
      (c * Real.log 3 - Real.log 2 + 1 / 3) * (N : ℝ) := by
    calc
      Real.log (acceleratedStep^[N] n : ℝ) - Real.log n ≤
          (oddCountLyapunov n N : ℝ) * Real.log 3 +
            (N : ℝ) * (1 / 3 - Real.log 2) := hbound
      _ ≤ (c * (N : ℝ)) * Real.log 3 +
            (N : ℝ) * (1 / 3 - Real.log 2) := by linarith
      _ = (c * Real.log 3 - Real.log 2 + 1 / 3) * (N : ℝ) := by ring
  have hlog : Real.log (acceleratedStep^[N] n : ℝ) < Real.log n := by linarith
  have hiterR : (0 : ℝ) < acceleratedStep^[N] n := by
    exact_mod_cast acceleratedStep_iterate_pos (show 0 < n by omega) N
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hltR : (acceleratedStep^[N] n : ℝ) < n :=
    (Real.log_lt_log_iff hiterR hnR).mp hlog
  exact_mod_cast hltR

/-- Sharper finite logarithmic estimate.  Its coefficient is negative exactly
when odd steps form strictly less than half of the prefix. -/
theorem log_iterate_le_two_count {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    Real.log (acceleratedStep^[N] n : ℝ) - Real.log n ≤
      (2 * (oddCountLyapunov n N : ℝ) - (N : ℝ)) * Real.log 2 := by
  induction N with
  | zero => simp [oddCountLyapunov]
  | succ N ih =>
      have hN : 1 ≤ acceleratedStep^[N] n := acceleratedStep_iterate_one_le hn N
      have hstep := log_acceleratedStep_sub_log_le_two hN
      rw [iterate_succ_apply']
      simp only [oddCountLyapunov_cast, sum_range_succ, Nat.cast_add, Nat.cast_one] at ih ⊢
      ring_nf at ih hstep ⊢
      linarith

/-- A finite, unconditional Terras descent test. -/
theorem acceleratedStep_iterate_lt_of_two_oddCountLyapunov_lt {n N : ℕ} (hn : 1 ≤ n)
    (hN : 2 * oddCountLyapunov n N < N) : acceleratedStep^[N] n < n := by
  have hNr : 2 * (oddCountLyapunov n N : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound := log_iterate_le_two_count hn N
  have hneg : (2 * (oddCountLyapunov n N : ℝ) - (N : ℝ)) * Real.log 2 < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hNr) hlog2
  have hlog : Real.log (acceleratedStep^[N] n : ℝ) < Real.log n := by linarith
  have hiterR : (0 : ℝ) < acceleratedStep^[N] n := by
    exact_mod_cast acceleratedStep_iterate_pos (show 0 < n by omega) N
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hltR : (acceleratedStep^[N] n : ℝ) < n :=
    (Real.log_lt_log_iff hiterR hnR).mp hlog
  exact_mod_cast hltR

/-- The non-strict form also covers prefixes with exactly half odd steps. -/
theorem acceleratedStep_iterate_le_of_two_oddCountLyapunov_le {n N : ℕ} (hn : 1 ≤ n)
    (hN : 2 * oddCountLyapunov n N ≤ N) : acceleratedStep^[N] n ≤ n := by
  have hNr : 2 * (oddCountLyapunov n N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hbound := log_iterate_le_two_count hn N
  have hnonpos : (2 * (oddCountLyapunov n N : ℝ) - (N : ℝ)) * Real.log 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hNr) hlog2
  have hlog : Real.log (acceleratedStep^[N] n : ℝ) ≤ Real.log n := by linarith
  have hiterR : (0 : ℝ) < acceleratedStep^[N] n := by
    exact_mod_cast acceleratedStep_iterate_pos (show 0 < n by omega) N
  have hleR : (acceleratedStep^[N] n : ℝ) ≤ n :=
    (Real.log_le_log_iff hiterR (by positivity : (0 : ℝ) < n)).mp hlog
  exact_mod_cast hleR

/-- If eventually the Cesàro odd count is bounded by `c*N`, with `c < 1/2`,
then some positive iterate is strictly below its starting value. -/
theorem exists_acceleratedStep_iterate_lt_of_eventually_oddCountLyapunov_le {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : 2 * c < 1) {N₀ : ℕ}
    (hcount : ∀ N ≥ N₀, (oddCountLyapunov n N : ℝ) ≤ c * (N : ℝ)) :
    ∃ N ≥ 1, acceleratedStep^[N] n < n := by
  let N := max 1 N₀
  have hN₁ : 1 ≤ N := le_max_left _ _
  have hN₀ : N₀ ≤ N := le_max_right _ _
  have hcountN := hcount N hN₀
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hreal : 2 * (oddCountLyapunov n N : ℝ) < (N : ℝ) := by
    calc
      2 * (oddCountLyapunov n N : ℝ) ≤ 2 * (c * (N : ℝ)) := by linarith
      _ < (N : ℝ) := by nlinarith
  have hnat : 2 * oddCountLyapunov n N < N := by exact_mod_cast hreal
  exact ⟨N, hN₁, acceleratedStep_iterate_lt_of_two_oddCountLyapunov_lt hn hnat⟩

/-- Kernel computation sanity check: the prefix of `3` has two odd entries, so
`2*2 < 5` and the general descent theorem applies. -/
example : acceleratedStep^[5] 3 < 3 :=
  acceleratedStep_iterate_lt_of_two_oddCountLyapunov_lt (by omega) (by decide)

/-- Equality at `1` after two steps shows why the strict descent test needs
`2*S_N < N`, not merely `2*S_N ≤ N`. -/
example : oddCountLyapunov 1 2 = 1 ∧ acceleratedStep^[2] 1 = 1 := by decide

/-!
# Cesàro frequencies of periodic orbits

This file proves a general periodic-prefix average theorem and applies it to the
classical and accelerated trivial Collatz cycles.  The two frequencies are
respectively `1 / 3` and `1 / 2`.
-/


open Function Filter Finset
open scoped Topology BigOperators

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
  simpa [nsmul_eq_mul, Nat.mul_comm, Nat.add_comm] using hp k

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

/-- A nonnegative periodic sequence has a Cesàro limit, equal to its average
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

/-- The same observable as a real number, suitable for finite averages. -/
noncomputable def oddReal (n : ℕ) : ℝ := if n % 2 = 1 then 1 else 0

lemma classical_orbit_one_periodic :
    Periodic (fun k => collatzStep^[k] 1) 3 := by
  intro k
  change collatzStep^[k + 3] 1 = collatzStep^[k] 1
  rw [iterate_add_apply]
  have hcycle : collatzStep^[3] 1 = 1 := by
    norm_num [iterate_succ_apply, collatzStep]
  rw [hcycle]

lemma accelerated_orbit_one_periodic :
    Periodic (fun k => acceleratedStep^[k] 1) 2 := by
  intro k
  change acceleratedStep^[k + 2] 1 = acceleratedStep^[k] 1
  rw [iterate_add_apply]
  have hcycle : acceleratedStep^[2] 1 = 1 := by
    norm_num [iterate_succ_apply, acceleratedStep]
  rw [hcycle]

/-- On the classical cycle `1 ↦ 4 ↦ 2 ↦ 1`, exactly one of three steps is odd. -/
theorem trivial_cycle_cesaro_frequency :
    Tendsto (fun N => prefixAverage (fun k => oddReal (collatzStep^[k] 1)) N)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have hp : Periodic (fun k => oddReal (collatzStep^[k] 1)) 3 := by
    intro k
    change oddReal (collatzStep^[k + 3] 1) = oddReal (collatzStep^[k] 1)
    rw [show collatzStep^[k + 3] 1 = collatzStep^[k] 1 from
      classical_orbit_one_periodic k]
  have hnonneg : ∀ k, 0 ≤ oddReal (collatzStep^[k] 1) := by
    intro k
    unfold oddReal
    split <;> norm_num
  convert tendsto_prefixAverage_of_periodic (m := 3) (by norm_num) hp hnonneg using 1
  have hsum : (∑ k ∈ range 3, oddReal (collatzStep^[k] 1)) = 1 := by
    simp only [sum_range_succ, sum_range_zero, zero_add]
    norm_num [oddReal, iterate_succ_apply, collatzStep]
  rw [hsum]
  norm_num

/-- On the accelerated cycle `1 ↦ 2 ↦ 1`, the odd-step frequency is `1 / 2`,
not `1 / 3`. -/
theorem accelerated_trivial_cycle_cesaro_frequency :
    Tendsto (fun N => prefixAverage (fun k => oddReal (acceleratedStep^[k] 1)) N)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hp : Periodic (fun k => oddReal (acceleratedStep^[k] 1)) 2 := by
    intro k
    change oddReal (acceleratedStep^[k + 2] 1) = oddReal (acceleratedStep^[k] 1)
    rw [show acceleratedStep^[k + 2] 1 = acceleratedStep^[k] 1 from
      accelerated_orbit_one_periodic k]
  have hnonneg : ∀ k, 0 ≤ oddReal (acceleratedStep^[k] 1) := by
    intro k
    unfold oddReal
    split <;> norm_num
  convert tendsto_prefixAverage_of_periodic (m := 2) (by norm_num) hp hnonneg using 1
  have hsum : (∑ k ∈ range 2, oddReal (acceleratedStep^[k] 1)) = 1 := by
    simp only [sum_range_succ, sum_range_zero, zero_add]
    norm_num [oddReal, iterate_succ_apply, acceleratedStep]
  rw [hsum]
  norm_num

/-- The two numerical frequencies in the preceding theorems are distinct. -/
theorem accelerated_frequency_ne_classical : (1 / 2 : ℝ) ≠ 1 / 3 := by
  norm_num

/-- Uniqueness of limits rules out assigning the classical frequency `1 / 3`
to the accelerated two-cycle. -/
theorem not_accelerated_trivial_cycle_frequency_one_third :
    ¬ Tendsto (fun N => prefixAverage (fun k => oddReal (acceleratedStep^[k] 1)) N)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  intro h
  have heq := tendsto_nhds_unique accelerated_trivial_cycle_cesaro_frequency h
  norm_num at heq

/-- The classical-cycle frequency lies below the logarithmic threshold. -/
theorem one_third_lt_log_two_div_log_three :
    (1 / 3 : ℝ) < Real.log 2 / Real.log 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog : Real.log 3 < 3 * Real.log 2 := by
    have h := Real.log_lt_log (show (0 : ℝ) < 3 by norm_num)
      (show (3 : ℝ) < 2 ^ 3 by norm_num)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  apply (lt_div_iff₀ hlog3).2
  nlinarith

/-- A natural-valued orbit is bounded by a single uniform constant. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every periodic sequence of natural numbers is bounded. -/
theorem bounded_natSequence_of_periodic {f : ℕ → ℕ} {m : ℕ}
    (hm : 0 < m) (hf : Periodic f m) : ∃ B : ℕ, ∀ k, f k ≤ B := by
  refine ⟨∑ k ∈ range m, f k, fun k => ?_⟩
  rw [← hf.map_mod_nat k]
  exact single_le_sum (fun i _ => Nat.zero_le (f i))
    (mem_range.mpr (Nat.mod_lt k hm))

/-- A well-founded descent interface.  If positive inputs stay positive, the
orbit of `1` is bounded, and every value greater than `1` has some strictly
smaller iterate, then every positive orbit is bounded.  The descent hypothesis
is explicit: this theorem does not prove it from a Cesàro condition. -/
theorem boundedOrbit_of_descent (T : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ n → 1 ≤ T n)
    (hone : BoundedOrbit T 1)
    (hdesc : ∀ n, 1 < n → ∃ k, T^[k] n < n) :
    ∀ n, 1 ≤ n → BoundedOrbit T n := by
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
        have : k = 0 := by omega
        subst k
        simp at hk
      have hpos_iter : ∀ j, 1 ≤ T^[j] n := by
        intro j
        induction j with
        | zero => simpa using hn
        | succ j ihj =>
            rw [iterate_succ_apply']
            exact hpos _ ihj
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (hpos_iter k)
      refine ⟨(∑ j ∈ range k, T^[j] n) + B, ?_⟩
      intro j
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ range k, T^[i] n :=
          single_le_sum (fun i _ => Nat.zero_le (T^[i] n)) (mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        have hb := hB (j - k)
        rw [hdecomp, iterate_add_apply]
        omega

lemma accelerated_orbit_one_bounded : BoundedOrbit acceleratedStep 1 := by
  exact bounded_natSequence_of_periodic (m := 2) (by norm_num)
    accelerated_orbit_one_periodic

/-- Conditional boundedness for accelerated Collatz.  The stopping-time
assumption is precisely an input to this theorem, not a proved consequence of
the (problematic) threshold statement in the brief. -/
theorem collatz_bounded_of_descent
    (hdesc : ∀ n, 1 < n → ∃ k, acceleratedStep^[k] n < n) :
    ∀ n, 1 ≤ n → BoundedOrbit acceleratedStep n :=
  boundedOrbit_of_descent acceleratedStep (fun _ hn => acceleratedStep_pos hn)
    accelerated_orbit_one_bounded hdesc


/-
Copyright (c) 2026.
Released under Apache 2.0 license.

Fair Bernoulli measures on binary sequence spaces, with explicit cylinder
masses, invariance under the one-sided shift, and the almost-everywhere
frequency theorem obtained from the strong law of large numbers.
-/

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory Topology


/-- The symbolic space of binary sequences. -/
abbrev SymbolSpace := ℕ → Bool

/-- The fair coin, regarded as a probability measure on `Bool`. -/
noncomputable def fairCoin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- The fair Bernoulli product measure on binary sequences. -/
noncomputable def bernMeasure : Measure SymbolSpace :=
  Measure.infinitePi (fun _ => fairCoin)

instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

instance : IsProbabilityMeasure bernMeasure := by
  unfold bernMeasure
  infer_instance

@[simp] lemma fairCoin_apply_singleton (b : Bool) :
    fairCoin {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [fairCoin]

/-- The indicator of `true`, as a real-valued observable on one bit. -/
def bitValue (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma fairCoin_integral_bitValue :
    ∫ b, bitValue b ∂fairCoin = 1 / 2 := by
  simp [fairCoin, bitValue, PMF.integral_eq_sum]

/-- The cylinder determined by a binary word on the coordinates `0, …, k-1`. -/
def cylinder {k : ℕ} (w : Fin k → Bool) : Set SymbolSpace :=
  {ω | ∀ i : Fin k, ω i = w i}

/-- An explicit finite box presentation of a prefix cylinder. -/
lemma cylinder_eq_pi {k : ℕ} (w : Fin k → Bool) :
    cylinder w = (Finset.range k : Set ℕ).pi
      (fun i => if h : i < k then {w ⟨i, h⟩} else Set.univ) := by
  ext ω
  constructor
  · intro hω i hi
    have hi' : i < k := by simpa using hi
    simp only [dif_pos hi']
    exact hω ⟨i, hi'⟩
  · intro hω i
    have hi : (i : ℕ) ∈ (Finset.range k : Set ℕ) := by simp
    have := hω (i : ℕ) hi
    simpa [i.isLt] using this

lemma measurableSet_cylinder {k : ℕ} (w : Fin k → Bool) :
    MeasurableSet (cylinder w) := by
  rw [cylinder_eq_pi]
  exact MeasurableSet.pi (Finset.range k).countable_toSet (fun _ _ => by measurability)

/-- Every length-`k` prefix cylinder has mass `(1/2)^k`. -/
@[simp] lemma bernMeasure_cylinder {k : ℕ} (w : Fin k → Bool) :
    bernMeasure (cylinder w) = (1 / 2 : ℝ≥0∞)^k := by
  rw [cylinder_eq_pi, bernMeasure, Measure.infinitePi_pi]
  · calc
      (∏ i ∈ Finset.range k, fairCoin
          (if h : i < k then {w ⟨i, h⟩} else Set.univ)) =
          ∏ _i ∈ Finset.range k, (2 : ℝ≥0∞)⁻¹ := by
        apply Finset.prod_congr rfl
        intro i hi
        have hi' : i < k := by simpa using hi
        simp [hi']
      _ = (1 / 2 : ℝ≥0∞)^k := by simp [one_div]
  · intro i hi
    split_ifs <;> measurability

/-- A bijective finite prefix code has exactly one residue in each cylinder. -/
lemma card_prefix_fiber_eq_one {k : ℕ} (code : Fin (2^k) → (Fin k → Bool))
    (hcode : Function.Bijective code) (w : Fin k → Bool) :
    (Finset.univ.filter fun n => code n = w).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  obtain ⟨n, hn⟩ := hcode.surjective w
  refine ⟨n, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hm
    exact hcode.injective (hm.trans hn.symm)
  · rintro rfl
    exact hn

/-- Conditional finite-to-symbolic bridge: a bijective prefix code on the
`2^k` residues gives exactly the fair-cylinder probability. -/
theorem finitePrefix_fraction_eq_cylinder {k : ℕ}
    (code : Fin (2^k) → (Fin k → Bool)) (hcode : Function.Bijective code)
    (w : Fin k → Bool) :
    ((Finset.univ.filter fun n => code n = w).card : ℝ≥0∞) / (2^k : ℝ≥0∞) =
      bernMeasure (cylinder w) := by
  rw [card_prefix_fiber_eq_one code hcode w, bernMeasure_cylinder]
  simpa [one_div] using (ENNReal.inv_pow (a := (2 : ℝ≥0∞)) (n := k))

/-- Range-form interface for the modular parity-prefix theorem: one residue
per word identifies the uniform finite fraction with the cylinder mass. -/
theorem rangePrefix_fraction_eq_cylinder_of_card {k : ℕ}
    (code : ℕ → (Fin k → Bool)) (w : Fin k → Bool)
    (hcard : ((Finset.range (2^k)).filter fun n => code n = w).card = 1) :
    (((Finset.range (2^k)).filter fun n => code n = w).card : ℝ≥0∞) /
        (2^k : ℝ≥0∞) = bernMeasure (cylinder w) := by
  rw [hcard, bernMeasure_cylinder]
  simpa [one_div] using (ENNReal.inv_pow (a := (2 : ℝ≥0∞)) (n := k))

/-- The shift preserves the fair Bernoulli product measure. -/
lemma measurePreserving_shift : MeasurePreserving shift bernMeasure bernMeasure where
  measurable := by
    exact measurable_pi_lambda shift (fun i => measurable_pi_apply (Nat.succ i))
  map_eq := by
    change Measure.map (fun (ω : SymbolSpace) (i : ℕ) => ω (Nat.succ i))
      (Measure.infinitePi (fun _ => fairCoin)) = Measure.infinitePi (fun _ => fairCoin)
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ => fairCoin) (f := Nat.succ) Nat.succ_injective

/-- The real indicator of the bit in coordinate `i`. -/
def coordinateIndicator (i : ℕ) (ω : SymbolSpace) : ℝ := bitValue (ω i)

lemma measurable_bitValue : Measurable bitValue := Measurable.of_discrete

lemma measurable_coordinateIndicator (i : ℕ) : Measurable (coordinateIndicator i) :=
  measurable_bitValue.comp (measurable_pi_apply i)

lemma integrable_coordinateIndicator (i : ℕ) :
    Integrable (coordinateIndicator i) bernMeasure := by
  apply Integrable.of_bound (measurable_coordinateIndicator i).aestronglyMeasurable 1
  filter_upwards [] with ω
  cases h : ω i <;> simp [coordinateIndicator, bitValue, h]

lemma identDistrib_eval (i j : ℕ) :
    IdentDistrib (fun ω : SymbolSpace => ω i) (fun ω : SymbolSpace => ω j)
      bernMeasure bernMeasure where
  aemeasurable_fst := (measurable_pi_apply i).aemeasurable
  aemeasurable_snd := (measurable_pi_apply j).aemeasurable
  map_eq := by simp [bernMeasure, Measure.infinitePi_map_eval]

lemma identDistrib_coordinateIndicator (i j : ℕ) :
    IdentDistrib (coordinateIndicator i) (coordinateIndicator j) bernMeasure bernMeasure := by
  change IdentDistrib (fun ω : SymbolSpace => bitValue (ω i))
    (fun ω : SymbolSpace => bitValue (ω j)) bernMeasure bernMeasure
  simpa only [Function.comp_def] using
    (identDistrib_eval i j).comp measurable_bitValue

lemma iIndepFun_coordinates :
    iIndepFun (fun i (ω : SymbolSpace) => ω i) bernMeasure := by
  simpa [bernMeasure] using
    (ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ => fairCoin) (X := fun _ => id) (fun _ => measurable_id))

lemma iIndepFun_coordinateIndicator :
    iIndepFun coordinateIndicator bernMeasure := by
  change iIndepFun (fun i (ω : SymbolSpace) => bitValue (ω i)) bernMeasure
  simpa only [Function.comp_def] using
    iIndepFun_coordinates.comp (fun _ => bitValue) (fun _ => measurable_bitValue)

lemma integral_coordinateIndicator_zero :
    ∫ ω, coordinateIndicator 0 ω ∂bernMeasure = 1 / 2 := by
  have hmap : Measure.map (fun ω : SymbolSpace => ω 0) bernMeasure = fairCoin := by
    simp [bernMeasure, Measure.infinitePi_map_eval]
  calc
    (∫ ω, coordinateIndicator 0 ω ∂bernMeasure) =
        ∫ b, bitValue b ∂Measure.map (fun ω : SymbolSpace => ω 0) bernMeasure :=
      (MeasureTheory.integral_map (measurable_pi_apply 0).aemeasurable
        measurable_bitValue.aestronglyMeasurable).symm
    _ = ∫ b, bitValue b ∂fairCoin := by rw [hmap]
    _ = 1 / 2 := fairCoin_integral_bitValue

/-- Almost surely, the empirical frequency of `true` coordinates tends to `1/2`.
This is proved by Etemadi's strong law, not by an unformalized appeal to Birkhoff. -/
theorem ae_tendsto_coordinate_average :
    ∀ᵐ ω ∂bernMeasure,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, coordinateIndicator i ω) / n)
        atTop (𝓝 (1 / 2)) := by
  rw [← integral_coordinateIndicator_zero]
  exact ProbabilityTheory.strong_law_ae_real coordinateIndicator
    (integrable_coordinateIndicator 0)
    (fun _ _ hij => iIndepFun_coordinateIndicator.indepFun hij)
    (fun i => identDistrib_coordinateIndicator i 0)

/-- Compatibility of the shift with prefix constraints. -/
lemma shift_preimage_cylinder {k : ℕ} (w : Fin k → Bool) :
    shift ⁻¹' cylinder w = {ω | ∀ i : Fin k, ω (Nat.succ (i : ℕ)) = w i} := by
  rfl

@[simp] lemma bernMeasure_shift_preimage_cylinder {k : ℕ} (w : Fin k → Bool) :
    bernMeasure (shift ⁻¹' cylinder w) = (1 / 2 : ℝ≥0∞)^k := by
  rw [measurePreserving_shift.measure_preimage
    (measurableSet_cylinder w).nullMeasurableSet, bernMeasure_cylinder]

@[simp] lemma shift_iterate_apply (i n : ℕ) (ω : SymbolSpace) :
    (shift^[i] ω) n = ω (n + i) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
      simp [Function.iterate_succ_apply', shift, ih,
        Nat.add_comm, Nat.add_left_comm]

lemma coordinateIndicator_eq_orbit (i : ℕ) (ω : SymbolSpace) :
    coordinateIndicator i ω = coordinateIndicator 0 (shift^[i] ω) := by
  simp only [coordinateIndicator, shift_iterate_apply, Nat.zero_add]

lemma birkhoffAverage_eq_coordinate_average (n : ℕ) (ω : SymbolSpace) :
    birkhoffAverage ℝ shift (coordinateIndicator 0) n ω =
      (∑ i ∈ Finset.range n, coordinateIndicator i ω) / n := by
  simp only [birkhoffAverage, birkhoffSum, ← coordinateIndicator_eq_orbit,
    smul_eq_mul, div_eq_inv_mul]

/-- Almost every binary sequence has Birkhoff frequency `1/2` for its first bit.
No assertion about Collatz stopping times or asymptotic density is made here. -/
theorem ae_tendsto_birkhoffAverage :
    ∀ᵐ ω ∂bernMeasure,
      Tendsto (fun n : ℕ => birkhoffAverage ℝ shift (coordinateIndicator 0) n ω)
        atTop (𝓝 (1 / 2)) := by
  filter_upwards [ae_tendsto_coordinate_average] with ω hω
  exact Tendsto.congr' (Eventually.of_forall fun n =>
    (birkhoffAverage_eq_coordinate_average n ω).symm) hω

/-- The one-step estimate used for Terras density: an odd step starting at
`n ≥ 2` multiplies `n` by at most `7/4`, while an even step halves it. -/
lemma log_acceleratedStep_sub_log_le_seven {n : ℕ} (hn : 2 ≤ n) :
    Real.log (acceleratedStep n : ℝ) - Real.log n ≤
      bitValue (oddBit n) * Real.log (7 / 2) - Real.log 2 := by
  have hn1 : 1 ≤ n := by omega
  by_cases h : n % 2 = 0
  · rw [log_acceleratedStep_even hn1 h]
    simp [oddBit, bitValue, h]
  · have ho : n % 2 = 1 := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hstepPos : (0 : ℝ) < acceleratedStep n := by
      exact_mod_cast acceleratedStep_pos (show 0 < n by omega)
    have hle : (acceleratedStep n : ℝ) ≤ (7 / 2 : ℝ) * ((n : ℝ) / 2) := by
      rw [acceleratedStep_cast_odd ho]
      linarith
    have hlog := Real.log_le_log hstepPos hle
    rw [Real.log_mul (by norm_num : (7 / 2 : ℝ) ≠ 0)
      (div_ne_zero (ne_of_gt hnR) (by norm_num : (2 : ℝ) ≠ 0)),
      Real.log_div (ne_of_gt hnR) (by norm_num : (2 : ℝ) ≠ 0)] at hlog
    have hbit : bitValue (oddBit n) = 1 := by simp [oddBit, bitValue, ho]
    rw [hbit]
    simp only [one_mul]
    linarith

/-- The real number of odd bits in the first `N` positions of an orbit. -/
noncomputable def prefixOddSum (n N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, bitValue (oddBit (acceleratedOrbit n k))

/-- No strict descent occurs at any time at most `N`. -/
def NoEarlyDescent (n N : ℕ) : Prop :=
  ∀ k ≤ N, n ≤ acceleratedOrbit n k

lemma log_orbit_sub_log_le_seven {n N : ℕ} (hn : 2 ≤ n)
    (hbad : NoEarlyDescent n N) :
    Real.log (acceleratedOrbit n N : ℝ) - Real.log n ≤
      prefixOddSum n N * Real.log (7 / 2) - (N : ℝ) * Real.log 2 := by
  induction N with
  | zero => simp [prefixOddSum]
  | succ N ih =>
      have hbadN : NoEarlyDescent n N := by
        intro k hk
        exact hbad k (hk.trans (Nat.le_succ N))
      have hiter : 2 ≤ acceleratedOrbit n N :=
        hn.trans (hbad N (Nat.le_succ N))
      have hstep := log_acceleratedStep_sub_log_le_seven hiter
      have hbound := ih hbadN
      rw [acceleratedOrbit_succ]
      calc
        Real.log (acceleratedStep (acceleratedOrbit n N) : ℝ) - Real.log n =
            (Real.log (acceleratedStep (acceleratedOrbit n N) : ℝ) -
              Real.log (acceleratedOrbit n N : ℝ)) +
            (Real.log (acceleratedOrbit n N : ℝ) - Real.log n) := by ring
        _ ≤ (bitValue (oddBit (acceleratedOrbit n N)) * Real.log (7 / 2) -
              Real.log 2) +
            (prefixOddSum n N * Real.log (7 / 2) - (N : ℝ) * Real.log 2) :=
          add_le_add hstep hbound
        _ = prefixOddSum n (N + 1) * Real.log (7 / 2) -
              ((N + 1 : ℕ) : ℝ) * Real.log 2 := by
          simp only [prefixOddSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
          ring

/-- The numerical inequality behind the exponent `11/20`. -/
lemma eleven_twentieth_log_neg :
    (11 / 20 : ℝ) * Real.log (7 / 2) - Real.log 2 < 0 := by
  have hpow : (7 / 2 : ℝ) ^ (11 : ℕ) < (2 : ℝ) ^ (20 : ℕ) := by
    norm_num [div_pow]
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (7 / 2 : ℝ) ^ (11 : ℕ)) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog ⊢
  linarith

/-- A prefix with no descent has odd-bit frequency strictly above `11/20`.
This is a finite statement and does not assert eventual Collatz descent. -/
lemma high_average_of_noEarlyDescent {n N : ℕ} (hn : 2 ≤ n) (hN : 0 < N)
    (hbad : NoEarlyDescent n N) : 11 / 20 < prefixOddSum n N / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogfac : 0 < Real.log (7 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hbound := log_orbit_sub_log_le_seven hn hbad
  have hnonneg : 0 ≤ Real.log (acceleratedOrbit n N : ℝ) - Real.log n := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hle : (n : ℝ) ≤ acceleratedOrbit n N := by exact_mod_cast hbad N le_rfl
    have hlog := Real.log_le_log hnR hle
    linarith
  by_contra h
  have havg : prefixOddSum n N / (N : ℝ) ≤ 11 / 20 := le_of_not_gt h
  have hcount : prefixOddSum n N ≤ (11 / 20 : ℝ) * N := by
    exact (div_le_iff₀ hNr).mp havg
  have hneg : prefixOddSum n N * Real.log (7 / 2) - (N : ℝ) * Real.log 2 < 0 := by
    calc
      prefixOddSum n N * Real.log (7 / 2) - (N : ℝ) * Real.log 2 ≤
          ((11 / 20 : ℝ) * N) * Real.log (7 / 2) - (N : ℝ) * Real.log 2 := by
        gcongr
      _ = (N : ℝ) * ((11 / 20 : ℝ) * Real.log (7 / 2) - Real.log 2) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hNr eleven_twentieth_log_neg
  linarith




/-- The word consisting of the first `N` coordinates of a binary sequence. -/
def wordPrefix (N : ℕ) (ω : SymbolSpace) : Fin N → Bool := fun i => ω i

/-- The real number of `true` bits in a finite binary word. -/
noncomputable def wordOddSum (N : ℕ) (w : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, bitValue (w i)

/-- The empirical frequency used in the strong law. -/
noncomputable def symbolicAverage (N : ℕ) (ω : SymbolSpace) : ℝ :=
  (∑ i ∈ Finset.range N, coordinateIndicator i ω) / N

/-- Words whose frequency of `true` bits is strictly above `11/20`. -/
noncomputable def highWords (N : ℕ) : Finset (Fin N → Bool) := by
  classical
  exact Finset.univ.filter (fun w => 11 / 20 < wordOddSum N w / (N : ℝ))

/-- The corresponding event on the Bernoulli sequence space. -/
def symbolicHigh (N : ℕ) : Set SymbolSpace :=
  {ω | 11 / 20 < symbolicAverage N ω}

lemma wordOddSum_parityPrefix (n N : ℕ) :
    wordOddSum N (parityPrefix N n) = prefixOddSum n N := by
  change (∑ i : Fin N, bitValue (oddBit (acceleratedStep^[i.val] n))) =
    ∑ k ∈ Finset.range N, bitValue (oddBit (acceleratedStep^[k] n))
  exact Fin.sum_univ_eq_sum_range
    (fun k => bitValue (oddBit (acceleratedStep^[k] n))) N

lemma symbolicAverage_eq_wordOddSum (N : ℕ) (ω : SymbolSpace) :
    symbolicAverage N ω = wordOddSum N (wordPrefix N ω) / (N : ℝ) := by
  unfold symbolicAverage wordOddSum wordPrefix coordinateIndicator
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => bitValue (ω i)) N).symm

@[simp] lemma mem_highWords {N : ℕ} {w : Fin N → Bool} :
    w ∈ highWords N ↔ 11 / 20 < wordOddSum N w / (N : ℝ) := by
  classical
  simp [highWords]

lemma symbolicHigh_eq_preimage (N : ℕ) :
    symbolicHigh N = wordPrefix N ⁻¹' (highWords N : Set (Fin N → Bool)) := by
  ext ω
  change (11 / 20 < symbolicAverage N ω) ↔ wordPrefix N ω ∈ highWords N
  rw [mem_highWords, ← symbolicAverage_eq_wordOddSum]

lemma preimage_wordPrefix_singleton {N : ℕ} (w : Fin N → Bool) :
    wordPrefix N ⁻¹' {w} = cylinder w := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, cylinder, Set.mem_ofPred_eq]
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

lemma measureReal_cylinder {N : ℕ} (w : Fin N → Bool) :
    bernMeasure.real (cylinder w) = (1 / 2 : ℝ) ^ N := by
  simp [MeasureTheory.measureReal_def, ENNReal.toReal_pow]

/-- The high-average event is exactly the disjoint finite union of the
cylinders indexed by `highWords`. -/
lemma measureReal_symbolicHigh (N : ℕ) :
    bernMeasure.real (symbolicHigh N) =
      (highWords N).card * (1 / 2 : ℝ) ^ N := by
  classical
  calc
    bernMeasure.real (symbolicHigh N) =
        bernMeasure.real (wordPrefix N ⁻¹' (highWords N : Set (Fin N → Bool))) := by
      rw [symbolicHigh_eq_preimage]
    _ = ∑ w ∈ highWords N, bernMeasure.real (wordPrefix N ⁻¹' {w}) := by
      symm
      apply sum_measureReal_preimage_singleton
      intro w hw
      rw [preimage_wordPrefix_singleton]
      exact measurableSet_cylinder w
      intro a ha
      exact measure_ne_top _ _
    _ = (highWords N).card * (1 / 2 : ℝ) ^ N := by
      simp [preimage_wordPrefix_singleton, measureReal_cylinder]

lemma measurable_symbolicAverage (N : ℕ) : Measurable (symbolicAverage N) := by
  unfold symbolicAverage
  apply Measurable.div_const
  exact Finset.measurable_sum _ (fun i _ => measurable_coordinateIndicator i)

lemma measurableSet_symbolicHigh (N : ℕ) : MeasurableSet (symbolicHigh N) := by
  exact measurableSet_lt measurable_const (measurable_symbolicAverage N)

/-- The strong law, converted to convergence in measure on a probability space,
gives the required zero limit for the high-frequency event. -/
lemma tendsto_measureReal_symbolicHigh :
    Tendsto (fun N => bernMeasure.real (symbolicHigh N)) atTop (𝓝 0) := by
  have hcm : TendstoInMeasure bernMeasure symbolicAverage atTop (fun _ => (1 / 2 : ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun N => (measurable_symbolicAverage N).aestronglyMeasurable)
    simpa only [symbolicAverage] using ae_tendsto_coordinate_average
  have hdist := (tendstoInMeasure_iff_measureReal_dist.mp hcm)
    (1 / 20 : ℝ) (by norm_num)
  change Tendsto (fun N => bernMeasure.real
    {ω | (1 / 20 : ℝ) ≤ dist (symbolicAverage N ω) (1 / 2)}) atTop (𝓝 0) at hdist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist
    (fun N => measureReal_nonneg) (fun N => measureReal_mono ?_)
  intro ω hω
  change 11 / 20 < symbolicAverage N ω at hω
  change (1 / 20 : ℝ) ≤ dist (symbolicAverage N ω) (1 / 2)
  rw [Real.dist_eq, abs_of_pos (by linarith : 0 < symbolicAverage N ω - 1 / 2)]
  linarith




/-- Starting points in `[2, 2^N)` having no strict descent through time `N`. -/
def badResidues (N : ℕ) : Finset ℕ :=
  (Finset.Ico 2 (2 ^ N)).filter (fun n => ∀ k ≤ N, n ≤ acceleratedOrbit n k)

/-- Their proportion among all `2^N` residues; this is only a convenient
intermediate normalization. -/
noncomputable def badRatio (N : ℕ) : ℝ :=
  (badResidues N).card / ((2 ^ N : ℕ) : ℝ)

/-- Their actual proportion among the integers in `[2, 2^N)`. -/
noncomputable def badFraction (N : ℕ) : ℝ :=
  (badResidues N).card / ((Finset.Ico 2 (2 ^ N)).card : ℝ)

lemma card_range_filter_highWords (N : ℕ) :
    ((Finset.range (2 ^ N)).filter
      (fun n => parityPrefix N n ∈ highWords N)).card = (highWords N).card := by
  classical
  calc
    ((Finset.range (2 ^ N)).filter
        (fun n => parityPrefix N n ∈ highWords N)).card =
        ∑ w ∈ highWords N, ((Finset.range (2 ^ N)).filter
          (fun n => parityPrefix N n = w)).card :=
      (Finset.sum_card_fiberwise_eq_card_filter
        (Finset.range (2 ^ N)) (highWords N) (parityPrefix N)).symm
    _ = ∑ _w ∈ highWords N, 1 := by
      apply Finset.sum_congr rfl
      intro w hw
      exact card_range_parityPrefix_eq N w
    _ = (highWords N).card := by simp

lemma badResidues_subset_high {N : ℕ} (hN : 0 < N) :
    badResidues N ⊆ (Finset.range (2 ^ N)).filter
      (fun n => parityPrefix N n ∈ highWords N) := by
  classical
  intro n hn
  simp only [badResidues, Finset.mem_filter, Finset.mem_Ico] at hn
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨hn.1.2, ?_⟩
  rw [mem_highWords, wordOddSum_parityPrefix]
  exact high_average_of_noEarlyDescent hn.1.1 hN hn.2

lemma card_badResidues_le_highWords {N : ℕ} (hN : 0 < N) :
    (badResidues N).card ≤ (highWords N).card := by
  rw [← card_range_filter_highWords N]
  exact Finset.card_le_card (badResidues_subset_high hN)

lemma badRatio_le_measureReal_symbolicHigh {N : ℕ} (hN : 0 < N) :
    badRatio N ≤ bernMeasure.real (symbolicHigh N) := by
  rw [measureReal_symbolicHigh]
  unfold badRatio
  have hc : ((badResidues N).card : ℝ) ≤ (highWords N).card := by
    exact_mod_cast card_badResidues_le_highWords hN
  calc
    ((badResidues N).card : ℝ) / ((2 ^ N : ℕ) : ℝ) ≤
        (highWords N).card / ((2 ^ N : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = (highWords N).card * (1 / 2 : ℝ) ^ N := by
      simp [div_eq_mul_inv]

lemma tendsto_badRatio : Tendsto badRatio atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_measureReal_symbolicHigh ?_ ?_
  · exact Eventually.of_forall (fun N => by unfold badRatio; positivity)
  · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    exact badRatio_le_measureReal_symbolicHigh hN

lemma badFraction_le_two_badRatio {N : ℕ} (hN : 2 ≤ N) :
    badFraction N ≤ 2 * badRatio N := by
  have hp4 : 4 ≤ 2 ^ N := by
    have h := Nat.pow_le_pow_right (n := 2) (by norm_num) hN
    norm_num at h
    exact h
  have hp2 : 2 ≤ 2 ^ N := by omega
  have hden : 0 < 2 ^ N - 2 := by omega
  have hpR : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
  have hdenR : (0 : ℝ) < (((2 ^ N - 2 : ℕ)) : ℝ) := by exact_mod_cast hden
  have hhalf : ((2 ^ N : ℕ) : ℝ) / 2 ≤ (((2 ^ N - 2 : ℕ)) : ℝ) := by
    rw [Nat.cast_sub hp2]
    have hp4R : (4 : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast hp4
    norm_num only [Nat.cast_ofNat]
    linarith
  unfold badFraction badRatio
  rw [Nat.card_Ico]
  calc
    ((badResidues N).card : ℝ) / (((2 ^ N - 2 : ℕ)) : ℝ) ≤
        ((badResidues N).card : ℝ) / (((2 ^ N : ℕ) : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    _ = 2 * (((badResidues N).card : ℝ) / ((2 ^ N : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hpR]

lemma tendsto_badFraction : Tendsto badFraction atTop (𝓝 0) := by
  have htwo : Tendsto (fun N => 2 * badRatio N) atTop (𝓝 0) := by
    simpa using tendsto_badRatio.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo ?_ ?_
  · exact Eventually.of_forall (fun N => by unfold badFraction; positivity)
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    exact badFraction_le_two_badRatio hN

/-- **Terras density theorem, finite-prefix form.**  The real proportion of
starting points `2 ≤ n < 2^N` for which no iterate up to time `N` is strictly
below `n` tends to zero.  This is a density statement only: it neither asserts
nor assumes pointwise Collatz descent. -/
theorem terras_density :
    Tendsto (fun N : ℕ =>
      (((Finset.Ico 2 (2 ^ N)).filter (fun n =>
        ∀ k ≤ N, n ≤ acceleratedOrbit n k)).card : ℝ) /
      ((Finset.Ico 2 (2 ^ N)).card : ℝ)) atTop (𝓝 0) := by
  exact tendsto_badFraction





/-!
# Bridge between the finite odd counts

`oddCount` counts through the Boolean observable, while `oddCountLyapunov` is
the natural-indicator form used in Euler's product formula.  They are equal;
the two forms are retained so that each checked proof remains transparent.
-/

lemma oddCountLyapunov_eq_oddCount (n N : ℕ) :
    oddCountLyapunov n N = oddCount n N := by
  unfold oddCountLyapunov oddCount
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : (acceleratedStep^[k] n) % 2 = 1 <;>
    simp [oddIndicatorNat, parityVector, oddBit, acceleratedOrbit, h]

/-- The exact Euler product formula, expressed with the module's public odd count. -/
theorem acceleratedOrbit_eq_eulerProduct {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    (acceleratedOrbit n N : ℝ) =
      (n : ℝ) * (3 : ℝ) ^ oddCount n N / (2 : ℝ) ^ N *
        correctionProduct n N := by
  rw [acceleratedOrbit, ← oddCountLyapunov_eq_oddCount]
  exact acceleratedStep_iterate_eq_factorProduct hn N

/-- The finite logarithmic Lyapunov estimate in Cesàro form. -/
theorem log_acceleratedOrbit_sub_log_le_cesaro {n N : ℕ}
    (hn : 1 ≤ n) (hN : 0 < N) :
    Real.log (acceleratedOrbit n N : ℝ) - Real.log n ≤
      (N : ℝ) * (cesaroMean n N * Real.log 3 - Real.log 2) +
        correctionSum n N := by
  rw [acceleratedOrbit, cesaroMean, ← oddCountLyapunov_eq_oddCount]
  exact log_iterate_sub_log_le_cesaro hn hN

/-- Unconditional finite descent when strictly fewer than half the steps are odd. -/
theorem acceleratedOrbit_lt_of_two_oddCount_lt {n N : ℕ} (hn : 1 ≤ n)
    (hN : 2 * oddCount n N < N) : acceleratedOrbit n N < n := by
  rw [← oddCountLyapunov_eq_oddCount] at hN
  exact acceleratedStep_iterate_lt_of_two_oddCountLyapunov_lt hn hN

/-- Uniform finite-prefix/cylinder identity for the Terras parity code. -/
theorem parityPrefix_fraction_eq_cylinder (k : ℕ) (w : Fin k → Bool) :
    (((Finset.range (2 ^ k)).filter fun n => parityPrefix k n = w).card : ℝ≥0∞) /
        (2 ^ k : ℝ≥0∞) = bernMeasure (cylinder w) :=
  rangePrefix_fraction_eq_cylinder_of_card (parityPrefix k) w
    (card_range_parityPrefix_eq k w)

/-!
# Explicit open interfaces: Lyapunov descent and Diophantine rigidity

The following definitions do **not** assert the open statements as theorems.
`DiophantineFinitePrefixRigidity` is the Level 4 exclusion hypothesis requested
in the brief.  `LyapunovDescentHypothesis` isolates the separate implication
from a low upper Cesàro frequency to an actual descent.  The latter is not a
consequence of the coarse estimate `correctionSum ≤ N/3` alone: that estimate
concerns the *coefficient* `3^S/2^N`, whose relation to actual stopping is the
well-known coefficient-stopping-time problem.
-/

/-- The upper Cesàro frequency of odd accelerated steps is below `θ`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < θ

/-- Level 4 hypothesis: the upper Cesàro frequency is below `thetaCrit` for
every positive integer `n > 1`.  This is an asymptotic limsup condition, not a
claim that every finite prefix avoids the symbolic high-frequency set. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

/-- The separate Level 1 descent implication required by the brief.  It is an
input to the conditional boundedness and convergence reductions below, not a
proved assertion.  In contrast, `terras_density` above is an unconditional
asymptotic density theorem and does not discharge this interface. -/
def LyapunovDescentHypothesis : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

/-- Conditional boundedness with both open interfaces visible.  Rigidity gives
the low-frequency premise for every integer; the descent interface converts it
into the well-founded stopping-time hypothesis used by `collatz_bounded_of_descent`. -/
theorem collatz_bounded_of_diophantine_rigidity_and_descent
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 1 ≤ n → OrbitBounded n := by
  have hdesc : ∀ n : ℕ, 1 < n → ∃ k : ℕ, acceleratedStep^[k] n < n := by
    intro n hn
    obtain ⟨N, hN, hdescent⟩ := hD n hn (hR.below_threshold n hn)
    exact ⟨N, hdescent⟩
  intro n hn
  have hbounded := collatz_bounded_of_descent hdesc n hn
  rcases hbounded with ⟨B, hB⟩
  exact ⟨B, fun k => hB k⟩

/-- Conditional convergence with both open interfaces visible.  The descent
interface already yields reaching `1` by strong induction; boundedness is only
its corollary.  This conditional reduction is separate from the unconditional
asymptotic statement `terras_density`, which supplies neither `hR` nor `hD`. -/
theorem collatz_reachesOne_of_diophantine_rigidity_and_descent
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  have hdesc : ∀ n : ℕ, 1 < n → ∃ k : ℕ, acceleratedStep^[k] n < n := by
    intro n hn
    obtain ⟨N, hN, hdescent⟩ := hD n hn (hR.below_threshold n hn)
    exact ⟨N, hdescent⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · exact ⟨0, by simp [hn1]⟩
      · have hnlt : 1 < n := by omega
        obtain ⟨k, hk⟩ := hdesc n hnlt
        have hm : 1 ≤ acceleratedOrbit n k :=
          acceleratedOrbit_pos (by omega) k
        obtain ⟨j, hj⟩ := ih (acceleratedOrbit n k) hk hm
        refine ⟨k + j, ?_⟩
        rw [acceleratedOrbit_add, hj]


end CollatzDeltaErgodic

-- Mechanical dependency audit of every public named theorem/lemma.

/-!
# Sublinear Korec contraction, binary entropy and dyadic modal operators

This autonomous module works in `CollatzSublinearEntropy` and imports only
Mathlib.  It proves the binomial entropy bounds, exact dyadic parity counts,
the requested sublinear logarithmic estimate, exponential Korec decay with an
explicit entropy gap, and the asymptotic dyadic box semantics.  No global
Collatz assertion and no custom foundational assumption is made.

The finite-residue and Chernoff arguments are adapted from
`azadveersingh/korec-lean`, commit
`b3ebb745f4d2380c095a05e54d73d9b38e415c64`, licensed Apache-2.0.
The entropy tails, sublinear estimate, explicit entropy-gap packaging and the
requested modal interface are assembled and newly verified in this module.

For `θ > thetaKorec`, the failed-descent estimate forces a *high* odd-step
frequency: `β(θ) = θ log 2 / log 3 > 1/2`.  The rare upper binomial tail is
therefore taken at `c` strictly between `1/2` and `β(θ)`.  The auxiliary
`(1-θ) log 2 / log 3` cutoff is not used as a substitute for this threshold.
-/

namespace CollatzSublinearEntropy

attribute [local instance] Classical.propDecidable


/-!
# Binary entropy and binomial tails

This standalone file uses Mathlib's natural-logarithm binary entropy
`Real.binEntropy`.  The normalized tail estimates below therefore use the
natural-logarithm gap `Real.log 2 - Real.binEntropy c`.

The rare *lower* tail is indexed by `j ≤ c k` when `c ≤ 1/2`; the rare
*upper* tail is indexed by `c k ≤ j` when `1/2 ≤ c`.  These two regimes must
not be interchanged.
-/


open scoped BigOperators
open Finset

/-- The natural-logarithm entropy defect at `c`. -/
noncomputable def entropyGap (c : ℝ) : ℝ := Real.log 2 - Real.binEntropy c

lemma entropyGap_pos_of_ne_half {c : ℝ} (hc : c ≠ (2 : ℝ)⁻¹) :
    0 < entropyGap c := by
  exact sub_pos.mpr (Real.binEntropy_lt_log_two.mpr hc)

lemma entropyGap_pos_of_lt_half {c : ℝ} (hc : c < (2 : ℝ)⁻¹) :
    0 < entropyGap c := by
  exact entropyGap_pos_of_ne_half (ne_of_lt hc)

lemma binEntropy_le_of_le_of_le_half {p c : ℝ}
    (hp0 : 0 ≤ p) (hpc : p ≤ c) (hc : c ≤ (2 : ℝ)⁻¹) :
    Real.binEntropy p ≤ Real.binEntropy c := by
  exact Real.binEntropy_strictMonoOn.monotoneOn
    ⟨hp0, hpc.trans hc⟩ ⟨hp0.trans hpc, hc⟩ hpc

lemma binEntropy_le_of_ge_of_half_le {p c : ℝ}
    (hc : (2 : ℝ)⁻¹ ≤ c) (hcp : c ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p ≤ Real.binEntropy c := by
  exact Real.binEntropy_strictAntiOn.antitoneOn
    ⟨hc, hcp.trans hp1⟩ ⟨hc.trans hcp, hp1⟩ hcp

/-- One term of the binomial expansion of `(p + (1-p))^k` is at most one. -/
lemma choose_mul_pow_mul_one_sub_pow_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k j : ℕ} (hjk : j ≤ k) :
    (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) ≤ 1 := by
  have hmem : j ∈ Finset.range (k + 1) := by simp; omega
  have hterm : p ^ j * (1 - p) ^ (k - j) * (Nat.choose k j : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1),
        p ^ i * (1 - p) ^ (k - i) * (Nat.choose k i : ℝ) := by
    apply Finset.single_le_sum (fun i _ => ?_) hmem
    positivity
  have hsum := add_pow p (1 - p) k
  rw [add_sub_cancel, one_pow] at hsum
  calc
    (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) =
        p ^ j * (1 - p) ^ (k - j) * (Nat.choose k j : ℝ) := by ring
    _ ≤ ∑ i ∈ Finset.range (k + 1),
        p ^ i * (1 - p) ^ (k - i) * (Nat.choose k i : ℝ) := hterm
    _ = 1 := hsum.symm

/-- The exact entropy upper bound for a binomial coefficient, including both
endpoints `j = 0` and `j = k`. -/
lemma choose_le_exp_mul_binEntropy {k j : ℕ} (hjk : j ≤ k) :
    (Nat.choose k j : ℝ) ≤
      Real.exp ((k : ℝ) * Real.binEntropy ((j : ℝ) / (k : ℝ))) := by
  by_cases hj0 : j = 0
  · subst j
    simp
  by_cases hjek : j = k
  · subst j
    simp [hj0]
  have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
  have hjlt : j < k := lt_of_le_of_ne hjk hjek
  have hkpos : 0 < k := hjpos.trans hjlt
  set p : ℝ := (j : ℝ) / (k : ℝ) with hpdef
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hp0 : 0 < p := div_pos (by exact_mod_cast hjpos) hkR
  have hp1 : p < 1 := by
    rw [hpdef, div_lt_one hkR]
    exact_mod_cast hjlt
  have hterm := choose_mul_pow_mul_one_sub_pow_le_one hp0.le hp1.le hjk
  have hc : 0 < (Nat.choose k j : ℝ) := by
    exact_mod_cast Nat.choose_pos hjk
  have hpos : 0 < (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) := by
    positivity
  have hlog := Real.log_le_log hpos hterm
  have hC : (Nat.choose k j : ℝ) ≠ 0 := ne_of_gt hc
  have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp0.ne'
  have hqpow : (1 - p) ^ (k - j) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hp1.ne')
  rw [Real.log_mul (mul_ne_zero hC hpj) hqpow,
    Real.log_mul hC hpj, Real.log_pow, Real.log_pow, Real.log_one] at hlog
  have hpk : p * (k : ℝ) = (j : ℝ) := by
    rw [hpdef]
    field_simp
  have hqk : (1 - p) * (k : ℝ) = ((k - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjk]
    rw [show ((k : ℝ) - (j : ℝ)) = (k : ℝ) - p * (k : ℝ) by rw [hpk]]
    ring
  have hH : (k : ℝ) * Real.binEntropy p =
      -((j : ℝ) * Real.log p + ((k - j : ℕ) : ℝ) * Real.log (1 - p)) := by
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]
    calc
      (k : ℝ) * (p * -Real.log p + (1 - p) * -Real.log (1 - p)) =
          -(p * (k : ℝ)) * Real.log p -
            ((1 - p) * (k : ℝ)) * Real.log (1 - p) := by ring
      _ = -((j : ℝ) * Real.log p + ((k - j : ℕ) : ℝ) * Real.log (1 - p)) := by
        rw [hpk, hqk]
        ring
  apply Real.le_exp_of_log_le
  rw [hH]
  linarith

/-- On the lower half, a binomial coefficient below `c k` is bounded by the
entropy at `c`, not by the generally larger entropy at `1/2`. -/
lemma choose_le_exp_lower {c : ℝ} (_hc0 : 0 ≤ c) (hc : c ≤ (2 : ℝ)⁻¹)
    {k j : ℕ} (hjk : j ≤ k) (hjc : (j : ℝ) ≤ c * (k : ℝ)) :
    (Nat.choose k j : ℝ) ≤ Real.exp ((k : ℝ) * Real.binEntropy c) := by
  by_cases hk : k = 0
  · subst k
    have hj : j = 0 := by omega
    subst j
    simp
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hp0 : 0 ≤ (j : ℝ) / (k : ℝ) := by positivity
  have hpc : (j : ℝ) / (k : ℝ) ≤ c := (div_le_iff₀ hkR).2 hjc
  have hH := binEntropy_le_of_le_of_le_half hp0 hpc hc
  exact (choose_le_exp_mul_binEntropy hjk).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg k)))

/-- On the upper half, a binomial coefficient above `c k` is bounded by the
entropy at `c`. -/
lemma choose_le_exp_upper {c : ℝ} (hc : (2 : ℝ)⁻¹ ≤ c) (_hc1 : c ≤ 1)
    {k j : ℕ} (hjk : j ≤ k) (hcj : c * (k : ℝ) ≤ (j : ℝ)) :
    (Nat.choose k j : ℝ) ≤ Real.exp ((k : ℝ) * Real.binEntropy c) := by
  by_cases hk : k = 0
  · subst k
    have hj : j = 0 := by omega
    subst j
    simp
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hcp : c ≤ (j : ℝ) / (k : ℝ) := (le_div_iff₀ hkR).2 hcj
  have hp1 : (j : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one₀ hkR]
    exact_mod_cast hjk
  have hH := binEntropy_le_of_ge_of_half_le hc hcp hp1
  exact (choose_le_exp_mul_binEntropy hjk).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg k)))

/-- Indices in `0, …, k` lying below the real threshold `c k`. -/
noncomputable def lowerTail (k : ℕ) (c : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (k + 1)).filter fun j => (j : ℝ) ≤ c * (k : ℝ)

/-- Indices in `0, …, k` lying above the real threshold `c k`. -/
noncomputable def upperTail (k : ℕ) (c : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (k + 1)).filter fun j => c * (k : ℝ) ≤ (j : ℝ)

@[simp] lemma mem_lowerTail {k j : ℕ} {c : ℝ} :
    j ∈ lowerTail k c ↔ j < k + 1 ∧ (j : ℝ) ≤ c * (k : ℝ) := by
  classical
  simp [lowerTail]

@[simp] lemma mem_upperTail {k j : ℕ} {c : ℝ} :
    j ∈ upperTail k c ↔ j < k + 1 ∧ c * (k : ℝ) ≤ (j : ℝ) := by
  classical
  simp [upperTail]

lemma lowerTail_card_le (k : ℕ) (c : ℝ) : (lowerTail k c).card ≤ k + 1 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

lemma upperTail_card_le (k : ℕ) (c : ℝ) : (upperTail k c).card ≤ k + 1 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- Unnormalized lower-tail sum, with no floor or ceiling in the threshold. -/
lemma sum_lowerTail_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (2 : ℝ)⁻¹) (k : ℕ) :
    (∑ j ∈ lowerTail k c, (Nat.choose k j : ℝ)) ≤
      ((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
  classical
  calc
    (∑ j ∈ lowerTail k c, (Nat.choose k j : ℝ)) ≤
        ∑ _j ∈ lowerTail k c, Real.exp ((k : ℝ) * Real.binEntropy c) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mem_lowerTail] at hj
      exact choose_le_exp_lower hc0 hc (by omega) hj.2
    _ = ((lowerTail k c).card : ℝ) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
      simp [nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact_mod_cast lowerTail_card_le k c

/-- Unnormalized upper-tail sum, with no floor or ceiling in the threshold. -/
lemma sum_upperTail_le {c : ℝ} (hc : (2 : ℝ)⁻¹ ≤ c) (hc1 : c ≤ 1) (k : ℕ) :
    (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) ≤
      ((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
  classical
  calc
    (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) ≤
        ∑ _j ∈ upperTail k c, Real.exp ((k : ℝ) * Real.binEntropy c) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mem_upperTail] at hj
      exact choose_le_exp_upper hc hc1 (by omega) hj.2
    _ = ((upperTail k c).card : ℝ) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
      simp [nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact_mod_cast upperTail_card_le k c

lemma two_pow_eq_exp_mul_log_two (k : ℕ) :
    (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- Exponential lower-tail estimate after division by `2^k`. -/
lemma normalized_lowerTail_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (2 : ℝ)⁻¹) (k : ℕ) :
    (∑ j ∈ lowerTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k ≤
      ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * entropyGap c) := by
  have hden : (0 : ℝ) < 2 ^ k := by positivity
  calc
    (∑ j ∈ lowerTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k ≤
        (((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c)) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right (sum_lowerTail_le hc0 hc k) hden.le
    _ = ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * entropyGap c) := by
      rw [two_pow_eq_exp_mul_log_two, mul_div_assoc, ← Real.exp_sub]
      congr 2
      simp only [entropyGap]
      ring

/-- Exponential upper-tail estimate after division by `2^k`. -/
lemma normalized_upperTail_le {c : ℝ} (hc : (2 : ℝ)⁻¹ ≤ c) (hc1 : c ≤ 1) (k : ℕ) :
    (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k ≤
      ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * entropyGap c) := by
  have hden : (0 : ℝ) < 2 ^ k := by positivity
  calc
    (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k ≤
        (((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c)) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right (sum_upperTail_le hc hc1 k) hden.le
    _ = ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * entropyGap c) := by
      rw [two_pow_eq_exp_mul_log_two, mul_div_assoc, ← Real.exp_sub]
      congr 2
      simp only [entropyGap]
      ring

open Filter Topology

/-- The polynomial factor in the tail estimates does not spoil exponential
convergence to zero. -/
lemma tendsto_succ_mul_exp_neg_mul (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * δ))
      atTop (𝓝 0) := by
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₀ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 δ hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [mul_comm, add_mul] using h₁.add h₀

/-- A lower tail strictly below `1/2` has fraction tending to zero. -/
lemma tendsto_normalized_lowerTail {c : ℝ} (hc0 : 0 ≤ c) (hc : c < (2 : ℝ)⁻¹) :
    Tendsto (fun k : ℕ =>
      (∑ j ∈ lowerTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k)
      atTop (𝓝 0) := by
  have hgap : 0 < entropyGap c := entropyGap_pos_of_lt_half hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_succ_mul_exp_neg_mul (entropyGap c) hgap) ?_ ?_
  · exact Eventually.of_forall fun k => by positivity
  · exact Eventually.of_forall fun k => normalized_lowerTail_le hc0 hc.le k

/-- An upper tail strictly above `1/2` has fraction tending to zero. -/
lemma tendsto_normalized_upperTail {c : ℝ} (hc : (2 : ℝ)⁻¹ < c) (hc1 : c ≤ 1) :
    Tendsto (fun k : ℕ =>
      (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k)
      atTop (𝓝 0) := by
  have hgap : 0 < entropyGap c := entropyGap_pos_of_ne_half (ne_of_gt hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_succ_mul_exp_neg_mul (entropyGap c) hgap) ?_ ?_
  · exact Eventually.of_forall fun k => by positivity
  · exact Eventually.of_forall fun k => normalized_upperTail_le hc.le hc1 k

/-- The upper half of an odd row of Pascal's triangle has exactly half of
all subsets. -/
lemma sum_choose_upperHalf_odd (m : ℕ) :
    (∑ j ∈ Finset.Ico (m + 1) (2 * m + 2), Nat.choose (2 * m + 1) j) = 4 ^ m := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : 2 * m + 2 - (m + 1) = m + 1 := by omega
  rw [hlen]
  calc
    (∑ i ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) (m + 1 + i)) =
        ∑ i ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) (m - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← Nat.choose_symm (show m + 1 + i ≤ 2 * m + 1 by omega)]
      congr 1
      omega
    _ = ∑ i ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) i := by
      simpa using Finset.sum_range_reflect (fun j => Nat.choose (2 * m + 1) j) (m + 1)
    _ = 4 ^ m := Nat.sum_range_choose_halfway m

/-- For an odd row, the threshold `1/2` selects precisely its upper half. -/
lemma upperTail_half_odd (m : ℕ) :
    upperTail (2 * m + 1) (2 : ℝ)⁻¹ = Finset.Ico (m + 1) (2 * m + 2) := by
  classical
  ext j
  simp only [mem_upperTail, Finset.mem_Ico]
  have hthr : (2 : ℝ)⁻¹ * ((2 * m + 1 : ℕ) : ℝ) ≤ (j : ℝ) ↔ m + 1 ≤ j := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    push_cast
    constructor
    · intro h
      by_contra hn
      have hj : j ≤ m := by omega
      have hjR : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
      nlinarith
    · intro h
      have hjR : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
      push_cast at hjR
      nlinarith
  rw [hthr]
  omega

@[simp] lemma normalized_upperTail_half_odd (m : ℕ) :
    (∑ j ∈ upperTail (2 * m + 1) (2 : ℝ)⁻¹,
      (Nat.choose (2 * m + 1) j : ℝ)) / (2 : ℝ) ^ (2 * m + 1) = 1 / 2 := by
  rw [upperTail_half_odd]
  have hreal : (∑ j ∈ Finset.Ico (m + 1) (2 * m + 2),
      (Nat.choose (2 * m + 1) j : ℝ)) = (4 : ℝ) ^ m := by
    exact_mod_cast sum_choose_upperHalf_odd m
  rw [hreal, pow_succ, pow_mul]
  norm_num
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

/-- Any upper tail with `c < 1/2` contains an odd row's upper half, and
consequently has normalized mass at least `1/2`. -/
lemma half_le_normalized_upperTail_of_lt_half {c : ℝ} (hc : c < (2 : ℝ)⁻¹) (m : ℕ) :
    1 / 2 ≤ (∑ j ∈ upperTail (2 * m + 1) c,
      (Nat.choose (2 * m + 1) j : ℝ)) / (2 : ℝ) ^ (2 * m + 1) := by
  classical
  have hsub : upperTail (2 * m + 1) (2 : ℝ)⁻¹ ⊆ upperTail (2 * m + 1) c := by
    intro j hj
    rw [mem_upperTail] at hj ⊢
    refine ⟨hj.1, ?_⟩
    exact (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _)).trans hj.2
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => by positivity :
      ∀ j ∈ upperTail (2 * m + 1) c, j ∉ upperTail (2 * m + 1) (2 : ℝ)⁻¹ →
        (0 : ℝ) ≤ (Nat.choose (2 * m + 1) j : ℝ))
  have hden : (0 : ℝ) < 2 ^ (2 * m + 1) := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum hden.le
  rwa [normalized_upperTail_half_odd] at hdiv

/-- **No exponentially small upper-tail bound is possible below `1/2`.**
Along odd rows the proposed right-hand side tends to zero, whereas the actual
upper-tail fraction remains at least `1/2`. -/
lemma exists_normalized_upperTail_exp_violation {c δ : ℝ}
    (hc : c < (2 : ℝ)⁻¹) (hδ : 0 < δ) :
    ∃ k : ℕ, ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * δ) <
      (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k := by
  have hodd : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr ?_
    intro b
    exact ⟨b, fun a ha => by omega⟩
  have ht := (tendsto_succ_mul_exp_neg_mul δ hδ).comp hodd
  have hev : ∀ᶠ m : ℕ in atTop,
      (((2 * m + 1 : ℕ) : ℝ) + 1) * Real.exp (-((2 * m + 1 : ℕ) : ℝ) * δ) < 1 / 2 :=
    ht.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨m, hm⟩ := hev.exists
  exact ⟨2 * m + 1, hm.trans_le (half_le_normalized_upperTail_of_lt_half hc m)⟩

lemma not_normalized_upperTail_exp_bound_of_lt_half {c δ : ℝ}
    (hc : c < (2 : ℝ)⁻¹) (hδ : 0 < δ) :
    ¬ ∀ k : ℕ, (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k ≤
      ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * δ) := by
  intro h
  obtain ⟨k, hk⟩ := exists_normalized_upperTail_exp_violation hc hδ
  exact (not_lt_of_ge (h k)) hk

/-- The Terras--Lagarias accelerated map: an odd step is immediately halved. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The first `k` bits of the accelerated parity vector. -/
def parityPrefix (k n : ℕ) : Fin k → Bool :=
  fun j => oddBit (acceleratedStep^[j.val] n)

/-- Number of odd entries among the first `k` accelerated iterates. -/
def oddCount (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if oddBit (acceleratedStep^[i] n) = true then 1 else 0

/-- The positions of odd entries in a finite accelerated parity prefix. -/
def prefixSupport (k n : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => parityPrefix k n i = true)

/-- The dyadic block used in the Korec estimate. -/
def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

@[simp] lemma oddCount_zero (n : ℕ) : oddCount n 0 = 0 := by
  simp [oddCount]

lemma oddCount_succ (n k : ℕ) :
    oddCount n (k + 1) = oddCount n k +
      (if oddBit (acceleratedStep^[k] n) = true then 1 else 0) := by
  unfold oddCount
  rw [Finset.sum_range_succ]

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

/-- The accelerated step descends a congruence modulo `2*M` to one modulo `M`. -/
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

/-- Equality of the input parity and of the accelerated steps modulo `2^k`
lifts to equality of the inputs modulo `2^(k+1)`. -/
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

/-- Reducing modulo `2^k` does not change the first `k` parity bits. -/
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

lemma parityPrefix_eq_of_modEq {k n m : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    parityPrefix k n = parityPrefix k m := by
  rw [← parityPrefix_mod k n, ← parityPrefix_mod k m]
  exact congrArg (parityPrefix k) h

/-- On `0, ..., 2^k-1`, the accelerated parity prefix is injective. -/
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
        ⟨acceleratedStep a.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      let b' : Fin (2 ^ k) :=
        ⟨acceleratedStep b.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      have ha'b' : a' = b' := ih htailMod
      have hstep : acceleratedStep a.val ≡ acceleratedStep b.val [MOD 2 ^ k] :=
        congrArg Fin.val ha'b'
      have hmod : a.val ≡ b.val [MOD 2 ^ (k + 1)] :=
        modEq_two_pow_succ_of_acceleratedStep_modEq hpar hstep
      exact hmod.eq_of_lt_of_lt a.isLt b.isLt

/-- Equality of length-`k` parity prefixes is congruence modulo `2^k`. -/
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

/-- Every binary word has a unique representative modulo `2^k`. -/
lemma exists_unique_parityPrefix (k : ℕ) (w : Fin k → Bool) :
    ∃! n : Fin (2 ^ k), parityPrefix k n.val = w := by
  exact (parityPrefixFinEquiv k).bijective.existsUnique w

/-- Powers of two are nonzero moduli; this local instance also covers `k = 0`. -/
local instance neZeroTwoPow (k : ℕ) : NeZero (2 ^ k) :=
  ⟨pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)⟩

/-- The accelerated parity prefix read on a residue modulo `2^k`. -/
def zmodPrefix (k : ℕ) (x : ZMod (2 ^ k)) : Fin k → Bool :=
  parityPrefix k x.val

@[simp] lemma zmodPrefix_natCast (k n : ℕ) :
    zmodPrefix k (n : ZMod (2 ^ k)) = parityPrefix k n := by
  unfold zmodPrefix
  rw [ZMod.val_natCast, parityPrefix_mod]

lemma zmodPrefix_injective (k : ℕ) : Function.Injective (zmodPrefix k) := by
  intro x y hxy
  apply ZMod.val_injective (2 ^ k)
  let x' : Fin (2 ^ k) := ⟨x.val, ZMod.val_lt x⟩
  let y' : Fin (2 ^ k) := ⟨y.val, ZMod.val_lt y⟩
  have hfin : x' = y' := parityPrefix_fin_injective k hxy
  exact congrArg Fin.val hfin

lemma zmodPrefix_bijective (k : ℕ) : Function.Bijective (zmodPrefix k) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨zmodPrefix_injective k, ?_⟩
  simp [ZMod.card]

/-- Gauss's modular form of the finite Terras encoding. -/
noncomputable def parityPrefixZModEquiv (k : ℕ) :
    ZMod (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (zmodPrefix_bijective k)

@[simp] lemma parityPrefixZModEquiv_apply (k : ℕ) (x : ZMod (2 ^ k)) :
    parityPrefixZModEquiv k x = zmodPrefix k x := rfl

lemma zmodPrefix_eq_iff {k : ℕ} {x y : ZMod (2 ^ k)} :
    zmodPrefix k x = zmodPrefix k y ↔ x = y := by
  constructor
  · intro h
    exact zmodPrefix_injective k h
  · intro h
    rw [h]

/-- The support of a word determines the word. -/
lemma prefix_eq_of_support_eq {k n m : ℕ}
    (h : prefixSupport k n = prefixSupport k m) :
    parityPrefix k n = parityPrefix k m := by
  funext i
  have hi := Finset.ext_iff.mp h i
  simp only [prefixSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact Bool.eq_iff_iff.mpr hi

/-- The odd count is the cardinality of the prefix support. -/
lemma oddCount_eq_card_prefixSupport (n k : ℕ) :
    oddCount n k = (prefixSupport k n).card := by
  unfold oddCount prefixSupport parityPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_boole _ _

/-- Exactly `choose k j` residues below `2^k` have `j` odd prefix entries. -/
theorem card_range_oddCount_eq (k j : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun n => oddCount n k = j)).card =
      Nat.choose k j := by
  classical
  have hcard := Finset.card_nbij
    (s := (Finset.range (2 ^ k)).filter (fun n => oddCount n k = j))
    (t := Finset.univ.powersetCard j)
    (fun n => prefixSupport k n) ?_ ?_ ?_
  · rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [← oddCount_eq_card_prefixSupport]
    exact hn.2
  · intro n hn m hm hnm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn hm
    have hp : parityPrefix k n = parityPrefix k m := prefix_eq_of_support_eq hnm
    exact (parityPrefix_eq_iff_modEq.mp hp).eq_of_lt_of_lt hn.1 hm.1
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    let w : Fin k → Bool := fun i => decide (i ∈ s)
    obtain ⟨n, hn, _⟩ := exists_unique_parityPrefix k w
    have hsupp : prefixSupport k n.val = s := by
      ext i
      simp [prefixSupport, hn, w]
    refine ⟨n.val, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨n.isLt, by rw [oddCount_eq_card_prefixSupport, hsupp, hs]⟩
    · exact hsupp

/-- Adding the modulus leaves the length-`k` parity prefix unchanged. -/
lemma parityPrefix_add_two_pow (k r : ℕ) :
    parityPrefix k (2 ^ k + r) = parityPrefix k r := by
  apply parityPrefix_eq_of_modEq
  simp [Nat.ModEq]

lemma oddCount_add_two_pow (k r : ℕ) :
    oddCount (2 ^ k + r) k = oddCount r k := by
  rw [oddCount_eq_card_prefixSupport, oddCount_eq_card_prefixSupport,
    prefixSupport, prefixSupport, parityPrefix_add_two_pow]

/-- The dyadic block is the translate of `range (2^k)` by `2^k`. -/
lemma dyadicBlock_eq_image (k : ℕ) :
    dyadicBlock k = (Finset.range (2 ^ k)).image (fun r => 2 ^ k + r) := by
  ext n
  simp only [dyadicBlock, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨n - 2 ^ k, by omega, by omega⟩
  · rintro ⟨r, hr, rfl⟩
    rw [Nat.pow_succ]
    omega

/-- The cardinality of the length-`k` dyadic block is `2^k`. -/
@[simp] theorem card_dyadicBlock (k : ℕ) : (dyadicBlock k).card = 2 ^ k := by
  rw [dyadicBlock_eq_image, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b h
    change 2 ^ k + a = 2 ^ k + b at h
    omega

/-- **Exact dyadic-block count.** Exactly `Nat.choose k j` integers in
`Ico (2^k) (2^(k+1))` have `j` odd entries among their first `k` accelerated
parities.  No side condition on `k` or `j` is needed. -/
theorem card_dyadicBlock_oddCount_eq (k j : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k = j)).card =
      Nat.choose k j := by
  classical
  rw [dyadicBlock_eq_image, Finset.filter_image,
    Finset.card_image_of_injective]
  · simpa only [oddCount_add_two_pow] using card_range_oddCount_eq k j
  · intro a b h
    change 2 ^ k + a = 2 ^ k + b at h
    omega

/-- The exact weighted count over all residues in `ZMod (2^k)`. -/
theorem card_zmod_oddCount_eq (k j : ℕ) :
    ((Finset.univ : Finset (ZMod (2 ^ k))).filter
      (fun x => oddCount x.val k = j)).card = Nat.choose k j := by
  classical
  have hcard := Finset.card_nbij
    (s := (Finset.univ : Finset (ZMod (2 ^ k))).filter
      (fun x => oddCount x.val k = j))
    (t := Finset.univ.powersetCard j)
    (fun x => prefixSupport k x.val) ?_ ?_ ?_
  · rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rwa [← oddCount_eq_card_prefixSupport]
  · intro x hx y hy hxy
    apply zmodPrefix_injective k
    exact prefix_eq_of_support_eq hxy
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    let w : Fin k → Bool := fun i => decide (i ∈ s)
    obtain ⟨n, hn, _⟩ := exists_unique_parityPrefix k w
    have hsupp : prefixSupport k n.val = s := by
      ext i
      simp [prefixSupport, hn, w]
    have hval : ((n.val : ZMod (2 ^ k)).val) = n.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt n.isLt]
    refine ⟨(n.val : ZMod (2 ^ k)), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hval, oddCount_eq_card_prefixSupport, hsupp, hs]
    · change prefixSupport k ((n.val : ZMod (2 ^ k)).val) = s
      rw [hval]
      exact hsupp

/-- The number of odd entries never exceeds the prefix length. -/
lemma oddCount_le_length (n k : ℕ) : oddCount n k ≤ k := by
  rw [oddCount_eq_card_prefixSupport]
  calc
    (prefixSupport k n).card ≤ Finset.univ.card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = k := by simp

/-- Exact lower-tail count, with no truncation or side condition on `j`. -/
theorem card_dyadicBlock_oddCount_lt (k j : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k < j)).card =
      ∑ l ∈ Finset.range j, Nat.choose k l := by
  classical
  let s := dyadicBlock k
  let g : ℕ → ℕ := fun n => oddCount n k
  have h := Finset.sum_card_fiberwise_eq_card_filter s (Finset.range j) g
  have hfiber : ∀ l : ℕ,
      (s.filter (fun n => g n = l)).card = Nat.choose k l := by
    intro l
    exact card_dyadicBlock_oddCount_eq k l
  simp_rw [hfiber] at h
  calc
    ((dyadicBlock k).filter (fun n => oddCount n k < j)).card =
        {i ∈ s | g i ∈ Finset.range j}.card := by
      congr 1
      ext n
      simp [s, g]
    _ = _ := h.symm

/-- Exact upper-tail count.  The sum stops at `k`, so it is empty when `j > k`. -/
theorem card_dyadicBlock_le_oddCount (k j : ℕ) :
    ((dyadicBlock k).filter (fun n => j ≤ oddCount n k)).card =
      ∑ l ∈ Finset.Ico j (k + 1), Nat.choose k l := by
  classical
  let s := dyadicBlock k
  let g : ℕ → ℕ := fun n => oddCount n k
  have h := Finset.sum_card_fiberwise_eq_card_filter s (Finset.Ico j (k + 1)) g
  have hfiber : ∀ l : ℕ,
      (s.filter (fun n => g n = l)).card = Nat.choose k l := by
    intro l
    exact card_dyadicBlock_oddCount_eq k l
  simp_rw [hfiber] at h
  calc
    ((dyadicBlock k).filter (fun n => j ≤ oddCount n k)).card =
        {i ∈ s | g i ∈ Finset.Ico j (k + 1)}.card := by
      congr 1
      ext n
      simp only [s, g, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨hn, hlo⟩
        exact ⟨hn, hlo, by have := oddCount_le_length n k; omega⟩
      · rintro ⟨hn, hlo, hhi⟩
        exact ⟨hn, hlo⟩
    _ = _ := h.symm

/-- The strict lower tail below a real multiple of the prefix length. -/
noncomputable def realLowerOddTail (k : ℕ) (c : ℝ) : Finset ℕ := by
  classical
  exact (dyadicBlock k).filter (fun n => (oddCount n k : ℝ) < c * (k : ℝ))

/-- The upper tail above a real multiple of the prefix length. -/
noncomputable def realUpperOddTail (k : ℕ) (c : ℝ) : Finset ℕ := by
  classical
  exact (dyadicBlock k).filter (fun n => c * (k : ℝ) ≤ (oddCount n k : ℝ))

lemma realLowerOddTail_eq_ceil (k : ℕ) (c : ℝ) :
    realLowerOddTail k c =
      (dyadicBlock k).filter (fun n => oddCount n k < Nat.ceil (c * (k : ℝ))) := by
  classical
  ext n
  simp [realLowerOddTail, Nat.lt_ceil]

lemma realUpperOddTail_eq_ceil (k : ℕ) (c : ℝ) :
    realUpperOddTail k c =
      (dyadicBlock k).filter (fun n => Nat.ceil (c * (k : ℝ)) ≤ oddCount n k) := by
  classical
  ext n
  simp [realUpperOddTail, Nat.ceil_le]

/-- Exact strict lower-tail count at a real threshold. -/
theorem card_realLowerOddTail (k : ℕ) (c : ℝ) :
    (realLowerOddTail k c).card =
      ∑ l ∈ Finset.range (Nat.ceil (c * (k : ℝ))), Nat.choose k l := by
  rw [realLowerOddTail_eq_ceil, card_dyadicBlock_oddCount_lt]

/-- Exact upper-tail count at a real threshold, with the ceiling conversion
made explicit.  This is the tail used for the corrected `c_theta < 1/2` case. -/
theorem card_realUpperOddTail (k : ℕ) (c : ℝ) :
    (realUpperOddTail k c).card =
      ∑ l ∈ Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1), Nat.choose k l := by
  rw [realUpperOddTail_eq_ceil, card_dyadicBlock_le_oddCount]

/-- The exact normalized upper-tail mass in the uniform dyadic block. -/
theorem realUpperOddTail_fraction (k : ℕ) (c : ℝ) :
    ((realUpperOddTail k c).card : ℝ) / (2 ^ k : ℕ) =
      ((∑ l ∈ Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1),
        Nat.choose k l : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  rw [card_realUpperOddTail]
  norm_num

/-- The same exact count on the literal interval notation. -/
theorem card_Ico_two_pow_oddCount_eq (k j : ℕ) :
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => oddCount n k = j)).card = Nat.choose k j := by
  exact card_dyadicBlock_oddCount_eq k j

/-- The binomial-count formula is valid in particular for `j = 0` and `j = k`. -/
theorem card_dyadicBlock_oddCount_zero (k : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k = 0)).card = 1 := by
  simp [card_dyadicBlock_oddCount_eq]

theorem card_dyadicBlock_oddCount_self (k : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k = k)).card = 1 := by
  simp [card_dyadicBlock_oddCount_eq]

/-- Counts beyond the prefix length vanish by the same unrestricted formula. -/
theorem card_dyadicBlock_oddCount_eq_zero_of_lt {k j : ℕ} (h : k < j) :
    ((dyadicBlock k).filter (fun n => oddCount n k = j)).card = 0 := by
  rw [card_dyadicBlock_oddCount_eq, Nat.choose_eq_zero_of_lt h]


/-- Binary Shannon entropy in natural-logarithm units, with zero values outside
of the open unit interval exactly as requested by the specification. -/
noncomputable def binaryShannonEntropy (p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then -p * Real.log p - (1 - p) * Real.log (1 - p) else 0

/-- On the closed unit interval the requested definition is Mathlib's entropy. -/
lemma binaryShannonEntropy_eq_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryShannonEntropy p = Real.binEntropy p := by
  by_cases hp0' : p = 0
  · subst p
    simp [binaryShannonEntropy]
  by_cases hp1' : p = 1
  · subst p
    simp [binaryShannonEntropy]
  have hp : 0 < p ∧ p < 1 := ⟨lt_of_le_of_ne hp0 (Ne.symm hp0'),
    lt_of_le_of_ne hp1 hp1'⟩
  rw [binaryShannonEntropy, if_pos hp, Real.binEntropy]
  simp only [Real.log_inv]
  ring

lemma binaryShannonEntropy_nonneg (p : ℝ) : 0 ≤ binaryShannonEntropy p := by
  by_cases hp : 0 < p ∧ p < 1
  · rw [binaryShannonEntropy_eq_binEntropy hp.1.le hp.2.le]
    exact Real.binEntropy_nonneg hp.1.le hp.2.le
  · rw [binaryShannonEntropy, if_neg hp]

lemma binaryShannonEntropy_le_logTwo (p : ℝ) :
    binaryShannonEntropy p ≤ Real.log 2 := by
  by_cases hp : 0 < p ∧ p < 1
  · rw [binaryShannonEntropy_eq_binEntropy hp.1.le hp.2.le]
    exact Real.binEntropy_le_log_two
  · rw [binaryShannonEntropy, if_neg hp]
    exact (Real.log_pos (by norm_num)).le

@[simp] lemma binaryShannonEntropy_half :
    binaryShannonEntropy (1 / 2) = Real.log 2 := by
  rw [binaryShannonEntropy_eq_binEntropy (by norm_num) (by norm_num)]
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]

/-- The binomial coefficient estimate using the requested entropy definition. -/
lemma choose_le_exp_mul_binaryShannonEntropy {k j : ℕ} (hjk : j ≤ k) :
    (Nat.choose k j : ℝ) ≤
      Real.exp ((k : ℝ) * binaryShannonEntropy ((j : ℝ) / (k : ℝ))) := by
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hp0 : 0 ≤ (j : ℝ) / (k : ℝ) := by positivity
  have hp1 : (j : ℝ) / (k : ℝ) ≤ 1 := by
    by_cases hk : k = 0
    · subst k
      simp
    · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      rw [div_le_one₀ hkpos]
      exact_mod_cast hjk
  rw [binaryShannonEntropy_eq_binEntropy hp0 hp1]
  exact choose_le_exp_mul_binEntropy hjk

/-- The requested upper-tail bound in unnormalized form. -/
lemma sum_upperTail_le_binaryShannonEntropy {c : ℝ}
    (hc : (2 : ℝ)⁻¹ < c) (hc1 : c < 1) (k : ℕ) :
    (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) ≤
      ((k : ℝ) + 1) * Real.exp ((k : ℝ) * binaryShannonEntropy c) := by
  rw [binaryShannonEntropy_eq_binEntropy (by linarith) (by linarith)]
  exact sum_upperTail_le hc.le hc1.le k

/-- The entropy gap attached to the requested entropy definition. -/
noncomputable def binaryEntropyGap (c : ℝ) : ℝ :=
  Real.log 2 - binaryShannonEntropy c

lemma binaryEntropyGap_pos {c : ℝ} (hc : c ≠ (2 : ℝ)⁻¹) :
    0 < binaryEntropyGap c := by
  by_cases hc0 : 0 ≤ c
  · by_cases hc1 : c ≤ 1
    · rw [binaryEntropyGap, binaryShannonEntropy_eq_binEntropy hc0 hc1]
      exact entropyGap_pos_of_ne_half hc
    · have hnot : ¬ (0 < c ∧ c < 1) := by push Not; intro h; linarith
      rw [binaryEntropyGap, binaryShannonEntropy, if_neg hnot]
      simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  · have hnot : ¬ (0 < c ∧ c < 1) := by push Not; intro h; linarith
    rw [binaryEntropyGap, binaryShannonEntropy, if_neg hnot]
    simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- The accelerated orbit, with time zero equal to its starting point. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] lemma acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

lemma acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n


/-- Number of odd values among `n, acceleratedStep n, …, acceleratedStep^[k-1] n`. -/
def oddCountRecursive (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCountRecursive n k + acceleratedStep^[k] n % 2

/-- Adding an even number does not change the first-step parity. -/
theorem T_two_mul_add (a x : ℕ) :
    acceleratedStep (2 * a + x) = 3 ^ (x % 2) * a + acceleratedStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [h, pow_zero, one_mul]
    unfold acceleratedStep
    split_ifs <;> omega
  · rw [h, pow_one]
    unfold acceleratedStep
    split_ifs <;> omega

/-- Terras' affine formula for a residue class modulo `2^k`. -/
theorem T_iterate_affine (r m k : ℕ) :
    ∀ i, i ≤ k →
      acceleratedStep^[i] (r + 2 ^ k * m) =
        3 ^ oddCountRecursive r i * 2 ^ (k - i) * m + acceleratedStep^[i] r := by
  intro i
  induction i with
  | zero => intro _; simp [oddCountRecursive, add_comm]
  | succ i ih =>
    intro hi
    obtain ⟨d, hd⟩ : ∃ d, k - i = d + 1 := ⟨k - i - 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      show k - (i + 1) = d by omega, hd, pow_succ,
      show 3 ^ oddCountRecursive r i * (2 ^ d * 2) * m =
        2 * (3 ^ oddCountRecursive r i * 2 ^ d * m) by ring,
      T_two_mul_add, oddCountRecursive, pow_add]
    ring

/-- The first `k` parities of `r + 2^k*m` agree with those of `r`. -/
theorem oddCountRecursive_add_two_pow_mul (r m k : ℕ) :
    ∀ i, i ≤ k → oddCountRecursive (r + 2 ^ k * m) i = oddCountRecursive r i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    obtain ⟨d, hd⟩ : ∃ d, k - i = d + 1 := ⟨k - i - 1, by omega⟩
    rw [oddCountRecursive, oddCountRecursive, ih (by omega), T_iterate_affine r m k i (by omega),
      hd, pow_succ,
      show 3 ^ oddCountRecursive r i * (2 ^ d * 2) * m =
        2 * (3 ^ oddCountRecursive r i * 2 ^ d * m) by ring]
    generalize 3 ^ oddCountRecursive r i * 2 ^ d * m = c
    omega

/-- Exact orbit upper bound, with `e = oddCountRecursive x i`. -/
theorem two_pow_mul_T_iterate_add_le (x : ℕ) :
    ∀ i, 2 ^ i * acceleratedStep^[i] x + 2 ^ i ≤
      3 ^ oddCountRecursive x i * (x + 2 ^ i)
  | 0 => by simp [oddCountRecursive]
  | i + 1 => by
    have ih := two_pow_mul_T_iterate_add_le x i
    rw [Function.iterate_succ_apply', oddCountRecursive, pow_succ 2 i, pow_add]
    generalize acceleratedStep^[i] x = y at ih ⊢
    generalize 2 ^ i = P at ih ⊢
    have hE : 1 ≤ 3 ^ oddCountRecursive x i := Nat.one_le_pow _ _ (by norm_num)
    generalize 3 ^ oddCountRecursive x i = E at ih hE ⊢
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · obtain ⟨z, rfl⟩ : ∃ z, y = 2 * z := ⟨y / 2, by omega⟩
      rw [show acceleratedStep (2 * z) = z by unfold acceleratedStep; split_ifs; omega, h, pow_zero, mul_one]
      nlinarith [Nat.mul_le_mul_right P hE]
    · obtain ⟨z, rfl⟩ : ∃ z, y = 2 * z + 1 := ⟨y / 2, by omega⟩
      rw [show acceleratedStep (2 * z + 1) = 3 * z + 2 by unfold acceleratedStep; split_ifs <;> omega,
        h, pow_one]
      nlinarith [Nat.zero_le (E * P)]

/-- On `[0,2^(k+1))`, `k` steps give `acceleratedStep^[k] n < 3^(e+1)`. -/
theorem T_iterate_lt_three_pow {n k : ℕ} (hn : n < 2 ^ (k + 1)) :
    acceleratedStep^[k] n < 3 ^ (oddCountRecursive n k + 1) := by
  have h4 := two_pow_mul_T_iterate_add_le n k
  have hP : 0 < 2 ^ k := by positivity
  have hE : 0 < 3 ^ oddCountRecursive n k := by positivity
  rw [pow_succ] at hn ⊢
  have h3 : 3 ^ oddCountRecursive n k * (n + 2 ^ k) <
      3 ^ oddCountRecursive n k * (3 * 2 ^ k) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hE
  have h : 2 ^ k * acceleratedStep^[k] n < 2 ^ k * (3 ^ oddCountRecursive n k * 3) := by
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left h

/-- Exact generating function of odd counts over a complete residue system. -/
theorem sum_pow_oddCountRecursive {R : Type*} [CommSemiring R] (t : R) :
    ∀ k, ∑ r ∈ Finset.range (2 ^ k), t ^ oddCountRecursive r k = (1 + t) ^ k
  | 0 => by simp [oddCountRecursive]
  | k + 1 => by
    rw [pow_succ 2 k, mul_two, Finset.sum_range_add, pow_succ,
      ← sum_pow_oddCountRecursive t k, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 := oddCountRecursive_add_two_pow_mul r 1 k k le_rfl
    have h2 := T_iterate_affine r 1 k k le_rfl
    simp only [Nat.sub_self, pow_zero, mul_one] at h2
    rw [mul_one] at h1
    rw [add_comm (2 ^ k) r, oddCountRecursive, oddCountRecursive, h1, h2]
    have h3 : 3 ^ oddCountRecursive r k % 2 = 1 := Nat.pow_mod 3 _ 2 ▸ by simp
    rcases Nat.mod_two_eq_zero_or_one (acceleratedStep^[k] r) with h | h
    · rw [h, show (3 ^ oddCountRecursive r k + acceleratedStep^[k] r) % 2 = 1 by omega]
      ring
    · rw [h, show (3 ^ oddCountRecursive r k + acceleratedStep^[k] r) % 2 = 0 by omega]
      ring

/-- Korec's exponent threshold, `log 3 / log 4`. -/
noncomputable def thetaKorec : ℝ := Real.log 3 / (2 * Real.log 2)

/-- The odd-step fraction actually occurring in the failed-descent estimate. -/
noncomputable def beta (θ : ℝ) : ℝ := θ * Real.log 2 / Real.log 3

/-- The auxiliary cutoff from the brief; it is below `1/2`, not above it. -/
noncomputable def cTheta (θ : ℝ) : ℝ := (1 - θ) * Real.log 2 / Real.log 3

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma thetaKorec_pos : 0 < thetaKorec := by
  exact div_pos log_three_pos (mul_pos (by norm_num) log_two_pos)

lemma thetaKorec_lt_one : thetaKorec < 1 := by
  rw [thetaKorec, div_lt_one (mul_pos (by norm_num) log_two_pos)]
  have h := Real.log_lt_log (show (0 : ℝ) < 3 by norm_num)
    (show (3 : ℝ) < 2 ^ 2 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h ⊢
  linarith

lemma beta_gt_half {θ : ℝ} (hθ : thetaKorec < θ) : 1 / 2 < beta θ := by
  rw [thetaKorec, div_lt_iff₀ (mul_pos (by norm_num) log_two_pos)] at hθ
  rw [beta, lt_div_iff₀ log_three_pos]
  nlinarith

lemma theta_pos_of_korec_lt {θ : ℝ} (hθ : thetaKorec < θ) : 0 < θ :=
  thetaKorec_pos.trans hθ

/-- At the critical exponent the odd-step cutoff is exactly one half, so the
strict Chernoff gap used below is not available. -/
lemma beta_thetaKorec : beta thetaKorec = 1 / 2 := by
  unfold beta thetaKorec
  field_simp [ne_of_gt log_two_pos, ne_of_gt log_three_pos]

lemma cTheta_pos {θ : ℝ} (hθ : θ < 1) : 0 < cTheta θ := by
  exact div_pos (mul_pos (sub_pos.mpr hθ) log_two_pos) log_three_pos

/-- Explicitly preserves the corrected auxiliary cutoff `cTheta < 1/2`. -/
lemma cTheta_lt_half {θ : ℝ} (hθ : thetaKorec < θ) : cTheta θ < 1 / 2 := by
  rw [thetaKorec, div_lt_iff₀ (mul_pos (by norm_num) log_two_pos)] at hθ
  rw [cTheta, div_lt_iff₀ log_three_pos]
  have h23 : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  nlinarith

lemma cTheta_mem_Ioo {θ : ℝ} (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    cTheta θ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨cTheta_pos hθ1, cTheta_lt_half hθ⟩

/-- For `β > 1/2`, an explicit Chernoff tilt has `1+t < 2*t^β`. -/
theorem exists_tilt {b : ℝ} (hb : 1 / 2 < b) :
    ∃ t : ℝ, 1 < t ∧ 1 + t < 2 * t ^ b := by
  set a := min b (3 / 4)
  have ha1 : 1 / 2 < a := lt_min hb (by norm_num)
  have ha2 : a ≤ 3 / 4 := min_le_right _ _
  set s := (2 * a - 1) / (2 * (1 - a))
  have hs : 0 < s := div_pos (by linarith) (by linarith)
  have ha3 : (1 : ℝ) - a ≠ 0 := by linarith
  have hs' : (1 - a) * s = (2 * a - 1) / 2 := by
    simp only [s]
    field_simp
  have ht : 1 < 1 + s := by linarith
  refine ⟨1 + s, ht, ?_⟩
  have hB : (1 + s) ^ (1 - a) ≤ 1 + (1 - a) * s :=
    rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)
  have hsplit : (1 + s) ^ a * (1 + s) ^ (1 - a) = 1 + s := by
    rw [← Real.rpow_add (by linarith), add_sub_cancel, Real.rpow_one]
  have hpos : 0 < (1 + s) ^ a := Real.rpow_pos_of_pos (by linarith) _
  have hbase : 1 + (1 + s) < 2 * (1 + s) ^ a := by
    have hD : 0 < 1 + (1 - a) * s := by nlinarith
    have hle : 1 + s ≤ (1 + s) ^ a * (1 + (1 - a) * s) := by
      calc
        1 + s = (1 + s) ^ a * (1 + s) ^ (1 - a) := hsplit.symm
        _ ≤ (1 + s) ^ a * (1 + (1 - a) * s) :=
          mul_le_mul_of_nonneg_left hB hpos.le
    have hlt : (1 + (1 + s)) * (1 + (1 - a) * s) < 2 * (1 + s) := by
      nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_right hcon hD.le]
  calc
    1 + (1 + s) < 2 * (1 + s) ^ a := hbase
    _ ≤ 2 * (1 + s) ^ b := by
      gcongr
      · exact ht.le
      · exact min_le_left _ _

/-- Bad residue prefixes: their last-step upper bound is too large to force
`n^θ` descent. -/
noncomputable def badRes (θ : ℝ) (k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter fun r =>
    (2 : ℝ) ^ (θ * k) < 3 ^ (oddCountRecursive r k + 1)

/-- Chernoff's inequality for the bad residue prefixes. -/
theorem card_badRes_mul_le {θ t : ℝ} (ht : 1 ≤ t) (k : ℕ) :
    (badRes θ k).card * t ^ (beta θ * k) ≤ t * (1 + t) ^ k := by
  have hl3 : 0 < Real.log 3 := log_three_pos
  have key : ∀ r ∈ badRes θ k,
      t ^ (beta θ * k) ≤ t ^ (oddCountRecursive r k + 1) := by
    intro r hr
    rw [badRes, Finset.mem_filter] at hr
    have hlog := Real.log_lt_log (by positivity) hr.2
    rw [Real.log_rpow (by norm_num), Real.log_pow] at hlog
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le ht ?_
    rw [beta, div_mul_eq_mul_div, div_le_iff₀ hl3]
    push_cast at hlog ⊢
    linarith
  calc
    (badRes θ k).card * t ^ (beta θ * k) =
        ∑ _r ∈ badRes θ k, t ^ (beta θ * k) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ badRes θ k, t ^ (oddCountRecursive r k + 1) := Finset.sum_le_sum key
    _ ≤ ∑ r ∈ Finset.range (2 ^ k), t ^ (oddCountRecursive r k + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity
    _ = t * (1 + t) ^ k := by
      simp_rw [pow_succ]
      rw [← Finset.sum_mul, sum_pow_oddCountRecursive]
      ring

/-- A good residue forces descent at exactly time `k`. -/
theorem iterate_lt_rpow_of_good {θ : ℝ} (hθ : 0 ≤ θ) {k r : ℕ}
    (hr : r < 2 ^ k)
    (hgood : ¬ (2 : ℝ) ^ (θ * k) < 3 ^ (oddCountRecursive r k + 1)) :
    (acceleratedStep^[k] (2 ^ k + r) : ℝ) < ((2 ^ k + r : ℕ) : ℝ) ^ θ := by
  have h1 := oddCountRecursive_add_two_pow_mul r 1 k k le_rfl
  rw [mul_one, add_comm] at h1
  have h5 := T_iterate_lt_three_pow (n := 2 ^ k + r) (k := k) (by rw [pow_succ]; omega)
  rw [h1] at h5
  push Not at hgood
  calc
    (acceleratedStep^[k] (2 ^ k + r) : ℝ) < ((3 ^ (oddCountRecursive r k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h5
    _ = (3 : ℝ) ^ (oddCountRecursive r k + 1) := by push_cast; rfl
    _ ≤ 2 ^ (θ * k) := hgood
    _ = ((2 : ℝ) ^ k) ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ ((2 ^ k + r : ℕ) : ℝ) ^ θ :=
      Real.rpow_le_rpow (by positivity)
        (by push_cast; linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]) hθ

/-- Failure of the requested sublinear descent at every positive time at most `k`. -/
def NoSublinearDescent (θ : ℝ) (n k : ℕ) : Prop :=
  ∀ m ∈ Finset.Icc 1 k, ¬ ((acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ)

/-- The exceptional integers in the dyadic box `[2^k,2^(k+1))`. -/
noncomputable def badBlock (θ : ℝ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (NoSublinearDescent θ · k)

/-- The exceptional fraction, normalized by the exact box size `2^k`. -/
noncomputable def badBlockFraction (θ : ℝ) (k : ℕ) : ℝ :=
  (badBlock θ k).card / ((2 : ℝ) ^ k)

@[simp] lemma card_dyadicBox (k : ℕ) :
    (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
  rw [Nat.card_Ico, pow_succ]
  omega

lemma badBlockFraction_eq_card_div_card (θ : ℝ) (k : ℕ) :
    badBlockFraction θ k =
      (badBlock θ k).card / ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) := by
  rw [badBlockFraction, card_dyadicBox, Nat.cast_pow]
  norm_num

lemma badBlockFraction_nonneg (θ : ℝ) (k : ℕ) : 0 ≤ badBlockFraction θ k := by
  unfold badBlockFraction
  positivity

lemma badBlockFraction_le_one (θ : ℝ) (k : ℕ) : badBlockFraction θ k ≤ 1 := by
  classical
  have hc : (badBlock θ k).card ≤ 2 ^ k := by
    calc
      (badBlock θ k).card ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := by
        apply Finset.card_le_card
        exact Finset.filter_subset _ _
      _ = 2 ^ k := card_dyadicBox k
  have hcR : ((badBlock θ k).card : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast hc
  unfold badBlockFraction
  exact (div_le_one (by positivity)).2 hcR

/-- At `k = 0`, `Icc 1 0` is empty, so the unique integer `1` in the box is
bad and the exceptional fraction is exactly one. -/
@[simp] lemma badBlockFraction_zero (θ : ℝ) : badBlockFraction θ 0 = 1 := by
  classical
  simp [badBlockFraction, badBlock, NoSublinearDescent]

/-- A bad integer in a positive-length box has a bad residue prefix. -/
lemma mem_badRes_of_mem_badBlock {θ : ℝ} (hθ : 0 ≤ θ) {k : ℕ} (hk : 1 ≤ k)
    {n : ℕ} (hn : n ∈ badBlock θ k) : n - 2 ^ k ∈ badRes θ k := by
  classical
  simp only [badBlock, Finset.mem_filter, Finset.mem_Ico] at hn
  rcases hn with ⟨⟨hkn, hnk⟩, hbad⟩
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  rw [hpow] at hnk
  have hr : n - 2 ^ k < 2 ^ k := by omega
  have heq : 2 ^ k + (n - 2 ^ k) = n := Nat.add_sub_of_le hkn
  rw [badRes, Finset.mem_filter]
  refine ⟨Finset.mem_range.mpr hr, ?_⟩
  by_contra hgood
  have hdesc := iterate_lt_rpow_of_good hθ hr hgood
  rw [heq] at hdesc
  exact hbad k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) hdesc

lemma badBlock_subset_image {θ : ℝ} (hθ : 0 ≤ θ) {k : ℕ} (hk : 1 ≤ k) :
    badBlock θ k ⊆ (badRes θ k).image (fun r => 2 ^ k + r) := by
  classical
  intro n hn
  have hr := mem_badRes_of_mem_badBlock hθ hk hn
  simp only [badBlock, Finset.mem_filter, Finset.mem_Ico] at hn
  exact Finset.mem_image.mpr ⟨n - 2 ^ k, hr, Nat.add_sub_of_le hn.1.1⟩

lemma card_badBlock_le {θ : ℝ} (hθ : 0 ≤ θ) {k : ℕ} (hk : 1 ≤ k) :
    (badBlock θ k).card ≤ (badRes θ k).card := by
  classical
  exact (Finset.card_le_card (badBlock_subset_image hθ hk)).trans Finset.card_image_le

/-- The explicit Chernoff tilt selected from the strict threshold inequality. -/
noncomputable def tilt (θ : ℝ) (hθ : thetaKorec < θ) : ℝ :=
  Classical.choose (exists_tilt (beta_gt_half hθ))

lemma one_lt_tilt (θ : ℝ) (hθ : thetaKorec < θ) : 1 < tilt θ hθ :=
  (Classical.choose_spec (exists_tilt (beta_gt_half hθ))).1

lemma tilt_pos (θ : ℝ) (hθ : thetaKorec < θ) : 0 < tilt θ hθ :=
  zero_lt_one.trans (one_lt_tilt θ hθ)

lemma tilt_estimate (θ : ℝ) (hθ : thetaKorec < θ) :
    1 + tilt θ hθ < 2 * tilt θ hθ ^ beta θ :=
  (Classical.choose_spec (exists_tilt (beta_gt_half hθ))).2

/-- Base of the exponential decay of the residue fraction. -/
noncomputable def decayRatio (θ : ℝ) (hθ : thetaKorec < θ) : ℝ :=
  (1 + tilt θ hθ) / (2 * tilt θ hθ ^ beta θ)

lemma decayRatio_pos (θ : ℝ) (hθ : thetaKorec < θ) : 0 < decayRatio θ hθ := by
  unfold decayRatio
  have ht := tilt_pos θ hθ
  have hp := Real.rpow_pos_of_pos ht (beta θ)
  positivity

lemma decayRatio_lt_one (θ : ℝ) (hθ : thetaKorec < θ) : decayRatio θ hθ < 1 := by
  unfold decayRatio
  have hp := Real.rpow_pos_of_pos (tilt_pos θ hθ) (beta θ)
  exact (div_lt_one (mul_pos (by norm_num) hp)).2 (tilt_estimate θ hθ)

/-- A non-entropy Chernoff bound for the exceptional fraction in each box. -/
lemma badBlockFraction_le_tilt (θ : ℝ) (hθ : thetaKorec < θ)
    {k : ℕ} (hk : 1 ≤ k) :
    badBlockFraction θ k ≤ tilt θ hθ * decayRatio θ hθ ^ k := by
  let t := tilt θ hθ
  set q := (1 + t) / t ^ beta θ with hqdef
  have ht : 1 < t := one_lt_tilt θ hθ
  have htp : 0 < t ^ beta θ := Real.rpow_pos_of_pos (by linarith) _
  have hbad : ((badRes θ k).card : ℝ) ≤ t * q ^ k := by
    have h := card_badRes_mul_le (θ := θ) ht.le k
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast] at h
    have hpos : 0 < (t ^ beta θ) ^ k := pow_pos htp k
    calc
      ((badRes θ k).card : ℝ) ≤ t * (1 + t) ^ k / (t ^ beta θ) ^ k := by
        rw [le_div_iff₀ hpos]
        simpa [mul_comm] using h
      _ = t * q ^ k := by rw [hqdef, div_pow]; ring
  have hc : ((badBlock θ k).card : ℝ) ≤ (badRes θ k).card := by
    exact_mod_cast card_badBlock_le (theta_pos_of_korec_lt hθ).le hk
  calc
    badBlockFraction θ k ≤ t * q ^ k / (2 : ℝ) ^ k := by
      unfold badBlockFraction
      exact div_le_div_of_nonneg_right (hc.trans hbad) (by positivity)
    _ = t * decayRatio θ hθ ^ k := by
      have hdecay : decayRatio θ hθ = q / 2 := by
        rw [decayRatio, hqdef]
        ring
      rw [hdecay]
      calc
        t * q ^ k / (2 : ℝ) ^ k = t * (q ^ k / (2 : ℝ) ^ k) := by ring
        _ = t * (q / 2) ^ k :=
          congrArg (fun x : ℝ => t * x) (div_pow q 2 k).symm

/-- Unabsorbed exponential rate `-log q`, which is strictly positive. -/
noncomputable def chernoffDelta0 (θ : ℝ) (hθ : thetaKorec < θ) : ℝ :=
  -Real.log (decayRatio θ hθ)

lemma chernoffDelta0_pos (θ : ℝ) (hθ : thetaKorec < θ) :
    0 < chernoffDelta0 θ hθ := by
  exact neg_pos.mpr (Real.log_neg (decayRatio_pos θ hθ) (decayRatio_lt_one θ hθ))

/-- Explicit positive rate after absorbing the tilt constant. -/
noncomputable def korecDelta (θ : ℝ) (hθ : thetaKorec < θ) : ℝ :=
  min (chernoffDelta0 θ hθ) (Real.log 2 / tilt θ hθ)

/-- Explicit time scale at which the tilt constant is absorbed by `k+1`. -/
noncomputable def korecK0 (θ : ℝ) (hθ : thetaKorec < θ) : ℕ := Nat.ceil (tilt θ hθ)

lemma korecDelta_pos (θ : ℝ) (hθ : thetaKorec < θ) : 0 < korecDelta θ hθ := by
  exact lt_min (chernoffDelta0_pos θ hθ)
    (div_pos log_two_pos (tilt_pos θ hθ))

lemma tilt_le_korecK0 (θ : ℝ) (hθ : thetaKorec < θ) :
    tilt θ hθ ≤ (korecK0 θ hθ : ℝ) := by
  exact Nat.le_ceil _

lemma exp_neg_chernoffDelta0 (θ : ℝ) (hθ : thetaKorec < θ) (k : ℕ) :
    Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) = decayRatio θ hθ ^ k := by
  rw [chernoffDelta0, neg_neg, mul_comm, Real.exp_nat_mul,
    Real.exp_log (decayRatio_pos θ hθ)]

/-- **Quantitative sublinear Korec contraction on a dyadic box.**  The
exceptional fraction is at most `(k+1) * exp (-δ*k)` for every `k`, including
`k = 0`; `δ = korecDelta θ hθ` is explicit and strictly positive. -/
theorem badBlockFraction_le_exp (θ : ℝ) (hθ : thetaKorec < θ) (_hθ1 : θ < 1) (k : ℕ) :
    badBlockFraction θ k ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)) := by
  have ht : 1 < tilt θ hθ := one_lt_tilt θ hθ
  have ht0 : 0 < tilt θ hθ := by linarith
  have hδ0 : 0 ≤ korecDelta θ hθ := (korecDelta_pos θ hθ).le
  by_cases hk0 : k = 0
  · subst k
    simp
  have hk : 1 ≤ k := by omega
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hsmall : (k : ℝ) < tilt θ hθ
  · refine (badBlockFraction_le_one θ k).trans ?_
    have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have hk2nat : 2 ≤ k + 1 := by omega
      exact_mod_cast hk2nat
    have hcoef : korecDelta θ hθ * (k : ℝ) ≤ Real.log 2 := by
      calc
        korecDelta θ hθ * (k : ℝ) ≤
            (Real.log 2 / tilt θ hθ) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hkR
        _ = (Real.log 2 * (k : ℝ)) / tilt θ hθ := by ring
        _ ≤ Real.log 2 := by
          apply (div_le_iff₀ ht0).2
          nlinarith [mul_le_mul_of_nonneg_left hsmall.le log_two_pos.le]
    have hexp : Real.exp (korecDelta θ hθ * (k : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
      calc
        Real.exp (korecDelta θ hθ * (k : ℝ)) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr hcoef
        _ = 2 := Real.exp_log (by norm_num)
        _ ≤ ((k + 1 : ℕ) : ℝ) := hk2
    calc
      (1 : ℝ) = Real.exp (-korecDelta θ hθ * (k : ℝ)) *
          Real.exp (korecDelta θ hθ * (k : ℝ)) := by
        rw [← Real.exp_add]
        simp
      _ ≤ Real.exp (-korecDelta θ hθ * (k : ℝ)) * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)) := by ring
  · have htk1 : tilt θ hθ ≤ ((k + 1 : ℕ) : ℝ) := by
      have htk : tilt θ hθ ≤ (k : ℝ) := le_of_not_gt hsmall
      push_cast
      linarith
    have hexp : Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) ≤
        Real.exp (-korecDelta θ hθ * (k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hδle : korecDelta θ hθ ≤ chernoffDelta0 θ hθ := min_le_left _ _
      nlinarith [mul_le_mul_of_nonneg_right hδle hkR]
    refine (badBlockFraction_le_tilt θ hθ hk).trans ?_
    calc
      tilt θ hθ * decayRatio θ hθ ^ k =
          tilt θ hθ * Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) := by
        rw [exp_neg_chernoffDelta0]
      _ ≤ tilt θ hθ * Real.exp (-korecDelta θ hθ * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp ht0.le
      _ ≤ ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right htk1 (Real.exp_nonneg _)

/-- After the explicit scale `korecK0`, the tilt constant is absorbed without
reducing the original Chernoff rate. -/
theorem badBlockFraction_le_chernoff_exp_of_k0_le (θ : ℝ) (hθ : thetaKorec < θ)
    (_hθ1 : θ < 1) {k : ℕ} (hk : korecK0 θ hθ ≤ k) :
    badBlockFraction θ k ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) := by
  have hk0pos : 0 < korecK0 θ hθ := Nat.ceil_pos.mpr (tilt_pos θ hθ)
  have hk1 : 1 ≤ k := by omega
  have htk : tilt θ hθ ≤ (k : ℝ) := by
    refine (tilt_le_korecK0 θ hθ).trans ?_
    exact_mod_cast hk
  have htk1 : tilt θ hθ ≤ ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  refine (badBlockFraction_le_tilt θ hθ hk1).trans ?_
  calc
    tilt θ hθ * decayRatio θ hθ ^ k =
        tilt θ hθ * Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) := by
      rw [exp_neg_chernoffDelta0]
    _ ≤ ((k + 1 : ℕ) : ℝ) * Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) :=
      mul_le_mul_of_nonneg_right htk1 (Real.exp_nonneg _)

/-- The same quantitative estimate in the brief's restricted range. -/
theorem korec_box_quantitative (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1)
    (k : ℕ) :
    badBlockFraction θ k ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)) :=
  badBlockFraction_le_exp θ hθ hθ1 k

/-- The dyadic-box statement with the actual box cardinality in the
denominator.  `badBlock` is definitionally the requested filter using times
precisely in `Icc 1 k`. -/
theorem korec_dyadic_exp (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) (k : ℕ) :
    ((badBlock θ k).card : ℝ) /
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)) := by
  rw [card_dyadicBox, Nat.cast_pow]
  norm_num
  simpa only [badBlockFraction, Nat.cast_add, Nat.cast_one, neg_mul] using
    badBlockFraction_le_exp θ hθ hθ1 k

/-- Named proposition form of the quantitative dyadic-box bound. -/
def BoxQuantBadDyadic (θ δ : ℝ) (k : ℕ) : Prop :=
  badBlockFraction θ k ≤
    ((k + 1 : ℕ) : ℝ) * Real.exp (-δ * (k : ℝ))

/-- Named proposition form of asymptotic disappearance of dyadic bad fractions. -/
def BoxAsBadDyadic (θ : ℝ) : Prop :=
  Tendsto (badBlockFraction θ) atTop (𝓝 0)

theorem boxQuantBadDyadic (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) (k : ℕ) :
    BoxQuantBadDyadic θ (korecDelta θ hθ) k :=
  badBlockFraction_le_exp θ hθ hθ1 k

lemma tendsto_korec_majorant (θ : ℝ) (hθ : thetaKorec < θ) :
    Tendsto (fun k : ℕ =>
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)))
      atTop (𝓝 0) := by
  let r := Real.exp (-korecDelta θ hθ)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (korecDelta_pos θ hθ))
  have hnat : Tendsto (fun k : ℕ => (k : ℝ) * r ^ k) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have hpow : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hsum := hnat.add hpow
  have heq : (fun k : ℕ =>
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ))) =
      (fun k : ℕ => (k : ℝ) * r ^ k + r ^ k) := by
    funext k
    have he : Real.exp (-korecDelta θ hθ * (k : ℝ)) = r ^ k := by
      rw [mul_comm (-korecDelta θ hθ) (k : ℝ), Real.exp_nat_mul]
    rw [he]
    push_cast
    ring
  rw [heq]
  simpa using hsum

/-- The exceptional dyadic-box fractions tend to zero. -/
theorem tendsto_badBlockFraction (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    Tendsto (badBlockFraction θ) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_korec_majorant θ hθ)
    (Eventually.of_forall (badBlockFraction_nonneg θ))
    (Eventually.of_forall (badBlockFraction_le_exp θ hθ hθ1))

theorem boxAsBadDyadic (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    BoxAsBadDyadic θ :=
  tendsto_badBlockFraction θ hθ hθ1

/-- Numbers in a box having the requested descent at a time in `Icc 1 k`. -/
noncomputable def goodBlock (θ : ℝ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
    (fun n => ¬ NoSublinearDescent θ n k)

noncomputable def goodBlockFraction (θ : ℝ) (k : ℕ) : ℝ :=
  (goodBlock θ k).card / ((2 : ℝ) ^ k)

lemma card_goodBlock_add_badBlock (θ : ℝ) (k : ℕ) :
    (goodBlock θ k).card + (badBlock θ k).card = 2 ^ k := by
  classical
  unfold goodBlock badBlock
  rw [Nat.add_comm]
  exact (Finset.card_filter_add_card_filter_not
    (s := Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    (fun n => NoSublinearDescent θ n k)).trans (card_dyadicBox k)

lemma goodBlockFraction_eq_one_sub (θ : ℝ) (k : ℕ) :
    goodBlockFraction θ k = 1 - badBlockFraction θ k := by
  have hc : ((goodBlock θ k).card : ℝ) + ((badBlock θ k).card : ℝ) =
      (2 : ℝ) ^ k := by
    exact_mod_cast card_goodBlock_add_badBlock θ k
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  unfold goodBlockFraction badBlockFraction
  field_simp
  linarith

/-- Membership in the good block is precisely the existential (“modal”)
descent statement, not a global Collatz assertion. -/
lemma mem_goodBlock_iff {θ : ℝ} {k n : ℕ} :
    n ∈ goodBlock θ k ↔
      n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) ∧
        ∃ m ∈ Finset.Icc 1 k, (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ := by
  classical
  simp only [goodBlock, Finset.mem_filter]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    unfold NoSublinearDescent at h
    push Not at h
    exact h
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    unfold NoSublinearDescent
    push Not
    exact h

/-- The complementary, positive-descent dyadic fractions tend to one. -/
theorem tendsto_goodBlockFraction (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    Tendsto (goodBlockFraction θ) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_badBlockFraction θ hθ hθ1)
  rw [sub_zero] at h
  exact h.congr (fun k => (goodBlockFraction_eq_one_sub θ k).symm)

/-- Expanded density-one corollary for the existential descent predicate. -/
theorem korec_dyadic_density_one (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    Tendsto (fun k : ℕ => ((goodBlock θ k).card : ℝ) /
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ)) atTop (𝓝 1) := by
  have heq : (fun k : ℕ => ((goodBlock θ k).card : ℝ) /
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ)) = goodBlockFraction θ := by
    funext k
    rw [card_dyadicBox, Nat.cast_pow]
    norm_num [goodBlockFraction]
  rw [heq]
  exact tendsto_goodBlockFraction θ hθ hθ1


/-- The real-valued odd indicator. -/
noncomputable def oddReal (n : ℕ) : ℝ := if n % 2 = 1 then 1 else 0

lemma acceleratedStep_cast_even {n : ℕ} (h : n % 2 = 0) :
    (acceleratedStep n : ℝ) = (n : ℝ) / 2 := by
  rw [acceleratedStep, if_pos h, Nat.cast_div_charZero (show 2 ∣ n by omega)]
  norm_num

lemma acceleratedStep_cast_odd {n : ℕ} (h : n % 2 = 1) :
    (acceleratedStep n : ℝ) = (3 * (n : ℝ) + 1) / 2 := by
  have hne : ¬ n % 2 = 0 := by omega
  rw [acceleratedStep, if_neg hne,
    Nat.cast_div_charZero (show 2 ∣ 3 * n + 1 by omega)]
  push_cast
  ring

lemma log_acceleratedStep_even {n : ℕ} (hn : 1 ≤ n) (h : n % 2 = 0) :
    Real.log (acceleratedStep n : ℝ) - Real.log n = -Real.log 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [acceleratedStep_cast_even h, Real.log_div hn0 (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- One-step logarithmic estimate with a lower `rpow` bound on the input. -/
lemma log_acceleratedStep_sub_log_le_sublinear {θ : ℝ} {n x : ℕ} (hn : 2 ≤ n) (hx : 1 ≤ x)
    (hxbound : (n : ℝ) ^ θ ≤ (x : ℝ)) :
    Real.log (acceleratedStep x : ℝ) - Real.log x ≤
      oddReal x * Real.log 3 - Real.log 2 +
        oddReal x * Real.log (1 + 1 / (3 * (n : ℝ) ^ θ)) := by
  by_cases h : x % 2 = 0
  · have hodd : ¬ x % 2 = 1 := by omega
    rw [log_acceleratedStep_even hx h]
    simp [oddReal, hodd]
  · have hodd : x % 2 = 1 := by omega
    have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hfactorPos : (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)) := by positivity
    have hfactor : (3 * (x : ℝ) + 1) / 2 =
        ((x : ℝ) * (3 / 2)) * (1 + 1 / (3 * (x : ℝ))) := by
      field_simp
    rw [acceleratedStep_cast_odd hodd, hfactor]
    rw [Real.log_mul (mul_ne_zero (ne_of_gt hxR) (by norm_num))
      (ne_of_gt hfactorPos)]
    rw [Real.log_mul (ne_of_gt hxR) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    have hθpos : (0 : ℝ) < (n : ℝ) ^ θ :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
    have hle : 1 + 1 / (3 * (x : ℝ)) ≤ 1 + 1 / (3 * (n : ℝ) ^ θ) := by
      gcongr
    have hlog := Real.log_le_log hfactorPos hle
    simp [oddReal, hodd]
    ring_nf at hlog ⊢
    linarith

/-- The requested sublinear logarithmic trajectory estimate. -/
theorem log_acceleratedOrbit_sub_log_le_sublinear {θ : ℝ} (hθ1 : θ ≤ 1)
    {n k : ℕ} (hn : 2 ≤ n)
    (hbad : ∀ m ∈ Finset.Icc 1 k, (n : ℝ) ^ θ ≤ (acceleratedOrbit n m : ℝ)) :
    Real.log (acceleratedOrbit n k : ℝ) - Real.log n ≤
      (oddCountRecursive n k : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 +
        (oddCountRecursive n k : ℝ) * Real.log (1 + 1 / (3 * (n : ℝ) ^ θ)) := by
  induction k with
  | zero => simp [oddCountRecursive]
  | succ k ih =>
      have hbadK : ∀ m ∈ Finset.Icc 1 k,
          (n : ℝ) ^ θ ≤ (acceleratedOrbit n m : ℝ) := by
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        exact hbad m (Finset.mem_Icc.mpr
          ⟨hm'.1, hm'.2.trans (Nat.le_succ k)⟩)
      have hxbound : (n : ℝ) ^ θ ≤ (acceleratedOrbit n k : ℝ) := by
        by_cases hk : k = 0
        · subst k
          simp only [acceleratedOrbit_zero]
          exact Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ n by omega)) hθ1
        · have hk1 : 1 ≤ k := by omega
          exact hbad k (Finset.mem_Icc.mpr ⟨hk1, Nat.le_succ k⟩)
      have hx : 1 ≤ acceleratedOrbit n k := by
        have hpos : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
        have hle : 0 < (acceleratedOrbit n k : ℝ) := hpos.trans_le hxbound
        exact_mod_cast (show 0 < acceleratedOrbit n k by exact_mod_cast hle)
      have hstep := log_acceleratedStep_sub_log_le_sublinear (θ := θ) hn hx hxbound
      have hbound := ih hbadK
      have hoddcast : oddReal (acceleratedOrbit n k) =
          ((acceleratedStep^[k] n % 2 : ℕ) : ℝ) := by
        by_cases h : (acceleratedStep^[k] n) % 2 = 1
        · simp [oddReal, acceleratedOrbit, h]
        · have h0 : (acceleratedStep^[k] n) % 2 = 0 := by omega
          simp [oddReal, acceleratedOrbit, h0]
      rw [hoddcast] at hstep
      rw [acceleratedOrbit_succ]
      simp only [oddCountRecursive, Nat.cast_add]
      ring_nf at hstep hbound ⊢
      linarith



/-- The recursive odd count used by the orbit estimates agrees with the Boolean
sum used by the parity-prefix counting component. -/
lemma oddCountRecursive_eq_oddCount (n k : ℕ) :
    oddCountRecursive n k = oddCount n k := by
  induction k with
  | zero => simp [oddCountRecursive, oddCount]
  | succ k ih =>
      rw [oddCountRecursive, oddCount_succ, ih]
      rcases Nat.mod_two_eq_zero_or_one (acceleratedStep^[k] n) with h | h <;>
        simp [oddBit, h]

/-- `1 - beta(theta)` is positive in the exponent range considered by Korec. -/
lemma beta_lt_one {θ : ℝ} (hθ1 : θ < 1) : beta θ < 1 := by
  have hlog : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hpos : 0 < Real.log 2 := log_two_pos
  rw [beta, div_lt_one log_three_pos]
  nlinarith [mul_lt_mul_of_pos_right hθ1 hpos]

/-- Entropic threshold halfway between `1/2` and the failed-descent threshold. -/
noncomputable def korecEntropyC (θ : ℝ) : ℝ := (1 / 2 + beta θ) / 2

/-- Positive entropy gap at `korecEntropyC`. -/
noncomputable def korecEntropyGap (θ : ℝ) : ℝ :=
  entropyGap (korecEntropyC θ)

/-- Explicit scale after which the additive `+1` in the finite orbit estimate is
absorbed by the gap between `korecEntropyC` and `beta`. -/
noncomputable def korecEntropyK0 (θ : ℝ) (_hθ : thetaKorec < θ) : ℕ :=
  Nat.ceil ((beta θ - korecEntropyC θ)⁻¹)

lemma half_lt_korecEntropyC {θ : ℝ} (hθ : thetaKorec < θ) :
    (2 : ℝ)⁻¹ < korecEntropyC θ := by
  have h := beta_gt_half hθ
  unfold korecEntropyC
  linarith

lemma korecEntropyC_lt_beta {θ : ℝ} (hθ : thetaKorec < θ) :
    korecEntropyC θ < beta θ := by
  have h := beta_gt_half hθ
  unfold korecEntropyC
  linarith

lemma korecEntropyC_lt_one {θ : ℝ} (hθ1 : θ < 1) : korecEntropyC θ < 1 := by
  have h := beta_lt_one hθ1
  have h0 : (2 : ℝ)⁻¹ < 1 := by norm_num
  unfold korecEntropyC
  linarith

lemma korecEntropyGap_pos (θ : ℝ) (hθ : thetaKorec < θ) :
    0 < korecEntropyGap θ := by
  apply entropyGap_pos_of_ne_half
  exact ne_of_gt (half_lt_korecEntropyC hθ)

lemma korecEntropyK0_pos (θ : ℝ) (hθ : thetaKorec < θ) :
    0 < korecEntropyK0 θ hθ := by
  apply Nat.ceil_pos.mpr
  exact inv_pos.mpr (sub_pos.mpr (korecEntropyC_lt_beta hθ))

lemma one_div_le_beta_sub_korecEntropyC (θ : ℝ) (hθ : thetaKorec < θ)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    1 / (k : ℝ) ≤ beta θ - korecEntropyC θ := by
  have hkpos : 0 < k := (korecEntropyK0_pos θ hθ).trans_le hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hbase : (beta θ - korecEntropyC θ)⁻¹ ≤ (k : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hpos : 0 < beta θ - korecEntropyC θ := sub_pos.mpr (korecEntropyC_lt_beta hθ)
  have hmul := mul_le_mul_of_nonneg_left hbase hpos.le
  rw [mul_inv_cancel₀ (ne_of_gt hpos)] at hmul
  exact (div_le_iff₀ hkR).2 (by nlinarith)

/-- A bad residue has odd count strictly above the entropic threshold. -/
lemma korecEntropyC_mul_lt_oddCountRecursive {θ : ℝ} (hθ : thetaKorec < θ)
    {k r : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) (hr : r ∈ badRes θ k) :
    korecEntropyC θ * (k : ℝ) < (oddCountRecursive r k : ℝ) := by
  have hkpos : 0 < k := (korecEntropyK0_pos θ hθ).trans_le hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hrcond := (Finset.mem_filter.mp hr).2
  have hlog := Real.log_lt_log (by positivity) hrcond
  rw [Real.log_rpow (by norm_num), Real.log_pow] at hlog
  have hbeta : beta θ * (k : ℝ) < (oddCountRecursive r k : ℝ) + 1 := by
    rw [beta, div_mul_eq_mul_div, div_lt_iff₀ log_three_pos]
    push_cast at hlog ⊢
    nlinarith
  have hsmall := one_div_le_beta_sub_korecEntropyC θ hθ hk
  have hmul := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg k)
  have hdiff : 1 ≤ (beta θ - korecEntropyC θ) * (k : ℝ) := by
    have hone : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp
    nlinarith
  nlinarith

/-- The bad block is dominated by the exact upper odd-count tail. -/
lemma card_badBlock_le_realUpperOddTail (θ : ℝ) (hθ : thetaKorec < θ)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    (badBlock θ k).card ≤ (realUpperOddTail k (korecEntropyC θ)).card := by
  classical
  have hkpos : 0 < k := (korecEntropyK0_pos θ hθ).trans_le hk
  have hk1 : 1 ≤ k := hkpos
  have hsub : (badRes θ k).image (fun r => 2 ^ k + r) ⊆
      realUpperOddTail k (korecEntropyC θ) := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    have hrcond := korecEntropyC_mul_lt_oddCountRecursive hθ hk hr
    rw [realUpperOddTail, Finset.mem_filter]
    constructor
    · rw [dyadicBlock_eq_image]
      exact Finset.mem_image.mpr ⟨r, (Finset.mem_filter.mp hr).1, rfl⟩
    · rw [oddCount_add_two_pow, ← oddCountRecursive_eq_oddCount]
      exact hrcond.le
  calc
    (badBlock θ k).card ≤ ((badRes θ k).image (fun r => 2 ^ k + r)).card :=
      Finset.card_le_card (badBlock_subset_image (theta_pos_of_korec_lt hθ).le hk1)
    _ ≤ (realUpperOddTail k (korecEntropyC θ)).card := Finset.card_le_card hsub

/-- Convert the exact ceiling-indexed tail to the entropy component's real tail. -/
lemma sum_realUpperOddTail_eq_upperTail (k : ℕ) (c : ℝ) :
    (∑ l ∈ Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1),
      (Nat.choose k l : ℝ)) = ∑ j ∈ upperTail k c, (Nat.choose k j : ℝ) := by
  have hset : Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1) = upperTail k c := by
    ext j
    simp [upperTail, Nat.ceil_le, and_comm]
  rw [hset]

/-- **Exponential Korec estimate with the explicit entropy gap.** -/
theorem badBlockFraction_le_entropyGap_exp (θ : ℝ) (hθ : thetaKorec < θ)
    (hθ1 : θ < 1) {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    badBlockFraction θ k ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecEntropyGap θ * (k : ℝ)) := by
  have hcard := card_badBlock_le_realUpperOddTail θ hθ hk
  have hfrac : badBlockFraction θ k ≤
      ((realUpperOddTail k (korecEntropyC θ)).card : ℝ) / (2 : ℝ) ^ k := by
    unfold badBlockFraction
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  calc
    badBlockFraction θ k ≤
        ((realUpperOddTail k (korecEntropyC θ)).card : ℝ) / (2 : ℝ) ^ k := hfrac
    _ = (∑ j ∈ upperTail k (korecEntropyC θ), (Nat.choose k j : ℝ)) /
        (2 : ℝ) ^ k := by
      rw [card_realUpperOddTail]
      push_cast
      rw [sum_realUpperOddTail_eq_upperTail]
    _ ≤ ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * entropyGap (korecEntropyC θ)) :=
      normalized_upperTail_le (half_lt_korecEntropyC hθ).le
        (korecEntropyC_lt_one hθ1).le k
    _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-korecEntropyGap θ * (k : ℝ)) := by
      simp only [korecEntropyGap, Nat.cast_add, Nat.cast_one]
      congr 2
      ring

/-- The gap used by the entropy-tail proof agrees with the requested
`binaryShannonEntropy` gap on the relevant interval. -/
lemma korecEntropyGap_eq_binaryEntropyGap {θ : ℝ}
    (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    korecEntropyGap θ = binaryEntropyGap (korecEntropyC θ) := by
  unfold korecEntropyGap binaryEntropyGap entropyGap
  rw [binaryShannonEntropy_eq_binEntropy
    (by have := half_lt_korecEntropyC hθ; positivity)
    (korecEntropyC_lt_one hθ1).le]

/-- The same estimate with the literal `binaryShannonEntropy` gap. -/
theorem badBlockFraction_le_requestedEntropyGap_exp
    (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    badBlockFraction θ k ≤ ((k + 1 : ℕ) : ℝ) *
      Real.exp (-binaryEntropyGap (korecEntropyC θ) * (k : ℝ)) := by
  rw [← korecEntropyGap_eq_binaryEntropyGap hθ hθ1]
  exact badBlockFraction_le_entropyGap_exp θ hθ hθ1 hk

/-- Literal dyadic-box denominator with the requested entropy gap. -/
theorem korec_dyadic_entropy_exp (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    ((badBlock θ k).card : ℝ) /
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) *
        Real.exp (-binaryEntropyGap (korecEntropyC θ) * (k : ℝ)) := by
  rw [card_dyadicBox, Nat.cast_pow]
  norm_num
  simpa only [badBlockFraction, Nat.cast_add, Nat.cast_one, neg_mul] using
    badBlockFraction_le_requestedEntropyGap_exp θ hθ hθ1 hk

/-- The brief's existential `k₀`, `δ` package, with `δ` an actual entropy gap. -/
theorem exists_korecEntropyDecay (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    ∃ k₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ k ≥ k₀,
      badBlockFraction θ k ≤
        ((k + 1 : ℕ) : ℝ) * Real.exp (-δ * (k : ℝ)) := by
  refine ⟨korecEntropyK0 θ hθ, binaryEntropyGap (korecEntropyC θ), ?_, ?_⟩
  · rw [← korecEntropyGap_eq_binaryEntropyGap hθ hθ1]
    exact korecEntropyGap_pos θ hθ
  · exact fun k hk => badBlockFraction_le_requestedEntropyGap_exp θ hθ hθ1 hk

/-- Quantitative dyadic box: at least proportion `p` of the block satisfies `P`. -/
def BoxQuantDyadic (k : ℕ) (p : ℝ) (P : ℕ → Prop) : Prop := by
  classical
  exact p ≤ ((dyadicBlock k).filter P).card / (2 ^ k : ℝ)

/-- Asymptotic dyadic necessity for a fixed predicate, exactly as requested. -/
def BoxAsDyadic (P : ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p P

/-- Family version needed for predicates whose time interval depends on `k`. -/
def BoxAsDyadicFamily (P : ℕ → ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p (P k)

lemma goodBlock_eq_filter (θ : ℝ) (k : ℕ) :
    goodBlock θ k = (dyadicBlock k).filter
      (fun n => ∃ m ∈ Finset.Icc 1 k, (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  classical
  ext n
  simp only [dyadicBlock, Finset.mem_filter, mem_goodBlock_iff]

/-- Direct modal corollary of density one for the finite-horizon good blocks. -/
theorem exists_boxQuantDyadic_korec (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1)
    {p : ℝ} (hp : p < 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p
      (fun n => ∃ m ∈ Finset.Icc 1 k, (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  have hev : ∀ᶠ k : ℕ in atTop, p < goodBlockFraction θ k :=
    (tendsto_goodBlockFraction θ hθ hθ1).eventually (Ioi_mem_nhds hp)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨k₀, fun k hk => ?_⟩
  have h := hk₀ k hk
  rw [BoxQuantDyadic, ← goodBlock_eq_filter]
  exact h.le

/-- Asymptotic necessity for the literal finite-horizon family. -/
theorem boxAsDyadicFamily_korec (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    BoxAsDyadicFamily (fun k n =>
      ∃ m ∈ Finset.Icc 1 k, (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  intro p hp
  exact exists_boxQuantDyadic_korec θ hθ hθ1 hp

/-- Asymptotic necessity for the fixed positive-time sublinear descent predicate.
Both restrictions are essential: `θ < 1` excludes the trivial superlinear regime,
and `0 < m` prevents the time-zero witness from trivializing the conclusion. -/
theorem boxAsDyadic_korec (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    BoxAsDyadic (fun n => ∃ m : ℕ, 0 < m ∧
      (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  intro p hp
  obtain ⟨k₀, hk₀⟩ := exists_boxQuantDyadic_korec θ hθ hθ1 hp
  refine ⟨k₀, fun k hk => ?_⟩
  have h := hk₀ k hk
  rw [BoxQuantDyadic] at h ⊢
  apply h.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card (by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨m, hm, hdesc⟩ := hn.2
    exact ⟨m, (Finset.mem_Icc.mp hm).1, hdesc⟩))


end CollatzSublinearEntropy

-- Mechanical dependency audit of every public named theorem/lemma.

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

/-!
# Level 5: frontier architecture and constructive reductions

This autonomous module separates proved reductions [P], conditional closures
[C], and open interfaces [H]. It makes no unconditional Collatz claim. The
ordinary binary observable `Nat.testBit` is kept distinct from accelerated
orbit parity, and `liminf` is not identified with `limsup`.
-/



namespace CollatzLevel5BitLength

/-!
# Exact bit-length dynamics of one accelerated Collatz step

`bitLength` is `Nat.size`, not a logarithm.  The even-step formula includes
zero.  For odd positive inputs the new size is exactly the old size or its
successor, and both alternatives have exact tests in terms of `3 * n + 1`.
No orbit or convergence assertion is made here.
-/


/-- Binary bit length, characterized by `Nat.size_le` and `Nat.lt_size_self`. -/
abbrev bitLength (n : ℕ) : ℕ := Nat.size n

/-- The Terras--Lagarias accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Exact doubling equation after an even accelerated step. -/
theorem two_mul_acceleratedStep_of_even {n : ℕ} (hn : n % 2 = 0) :
    2 * acceleratedStep n = n := by
  unfold acceleratedStep
  rw [if_pos hn]
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  have h := Nat.div_mul_cancel hdiv
  omega

/-- Exact doubling equation after an odd accelerated step. -/
theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    2 * acceleratedStep n = 3 * n + 1 := by
  unfold acceleratedStep
  rw [if_neg (by omega)]
  have hdiv : 2 ∣ 3 * n + 1 := by omega
  have h := Nat.div_mul_cancel hdiv
  omega

/-- Halving an even natural decreases its bit length by exactly one.
At zero both sides are zero because natural subtraction is truncated. -/
theorem size_acceleratedStep_of_even {n : ℕ} (hn : n % 2 = 0) :
    Nat.size (acceleratedStep n) = Nat.size n - 1 := by
  by_cases hzero : n = 0
  · subst n
    decide
  have hnpos : 0 < n := Nat.pos_of_ne_zero hzero
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  have htwo : 2 ≤ n := by omega
  have hqpos : 0 < n / 2 := Nat.div_pos htwo (by norm_num)
  have hmul : n / 2 * 2 = n := Nat.div_mul_cancel hdiv
  have hsize : Nat.size n = Nat.size (n / 2) + 1 := by
    calc
      Nat.size n = Nat.size (n / 2 * 2) := congrArg Nat.size hmul.symm
      _ = Nat.size (n / 2) + 1 := by
        simpa [Nat.shiftLeft_eq_mul_pow] using
          (Nat.size_shiftLeft (m := n / 2) (Nat.ne_of_gt hqpos) 1)
  have hstep : acceleratedStep n = n / 2 := by simp [acceleratedStep, hn]
  rw [hstep, hsize]
  omega

/-- An odd accelerated step strictly increases the input. -/
theorem lt_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    n < acceleratedStep n := by
  have hdouble := two_mul_acceleratedStep_of_odd hn
  omega

/-- After an odd step, the old bit length is a lower bound and its successor
is an upper bound.  Positivity is retained as an explicit interface hypothesis,
although oddness already implies it. -/
theorem size_acceleratedStep_bounds_of_odd_pos {n : ℕ} (_hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size n ≤ Nat.size (acceleratedStep n) ∧
      Nat.size (acceleratedStep n) ≤ Nat.size n + 1 := by
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hgrow := lt_acceleratedStep_of_odd hodd
  have hlower : Nat.size n ≤ Nat.size (acceleratedStep n) :=
    Nat.size_le_size (Nat.le_of_lt hgrow)
  have hnlt : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have hpow : 2 * 2 ^ (Nat.size n + 1) = 4 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hupperlt : acceleratedStep n < 2 ^ (Nat.size n + 1) := by
    omega
  exact ⟨hlower, Nat.size_le.mpr hupperlt⟩

/-- The odd-step size has exactly the two possible values. -/
theorem size_acceleratedStep_eq_or_eq_add_one_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size (acceleratedStep n) = Nat.size n ∨
      Nat.size (acceleratedStep n) = Nat.size n + 1 := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  omega

/-- Exact overflow characterization of the size-increasing odd case. -/
theorem size_acceleratedStep_eq_add_one_iff_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size (acceleratedStep n) = Nat.size n + 1 ↔
      2 ^ (Nat.size n + 1) ≤ 3 * n + 1 := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  constructor
  · intro hsize
    have hlt : Nat.size n < Nat.size (acceleratedStep n) := by omega
    have hle : 2 ^ Nat.size n ≤ acceleratedStep n := Nat.lt_size.mp hlt
    omega
  · intro hoverflow
    have hle : 2 ^ Nat.size n ≤ acceleratedStep n := by omega
    have hlt : Nat.size n < Nat.size (acceleratedStep n) := Nat.lt_size.mpr hle
    omega

/-- Exact non-overflow characterization of the size-preserving odd case. -/
theorem size_acceleratedStep_eq_iff_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size (acceleratedStep n) = Nat.size n ↔
      3 * n + 1 < 2 ^ (Nat.size n + 1) := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  constructor
  · intro hsize
    have hlt : acceleratedStep n < 2 ^ Nat.size n := by
      rw [← hsize]
      exact Nat.lt_size_self _
    omega
  · intro hnonoverflow
    have hlt : acceleratedStep n < 2 ^ Nat.size n := by omega
    have hle : Nat.size (acceleratedStep n) ≤ Nat.size n := Nat.size_le.mpr hlt
    omega

/-- The size increases exactly on overflow and stays fixed exactly otherwise. -/
theorem size_acceleratedStep_cases_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    (2 ^ (Nat.size n + 1) ≤ 3 * n + 1 ∧
        Nat.size (acceleratedStep n) = Nat.size n + 1) ∨
      (3 * n + 1 < 2 ^ (Nat.size n + 1) ∧
        Nat.size (acceleratedStep n) = Nat.size n) := by
  by_cases hoverflow : 2 ^ (Nat.size n + 1) ≤ 3 * n + 1
  · exact Or.inl ⟨hoverflow,
      (size_acceleratedStep_eq_add_one_iff_of_odd_pos hn hodd).mpr hoverflow⟩
  · have hnonoverflow : 3 * n + 1 < 2 ^ (Nat.size n + 1) := by omega
    exact Or.inr ⟨hnonoverflow,
      (size_acceleratedStep_eq_iff_of_odd_pos hn hodd).mpr hnonoverflow⟩

/-! The requested boundary tests, including both odd alternatives and zero. -/

theorem test_zero :
    acceleratedStep 0 = 0 ∧ Nat.size (acceleratedStep 0) = Nat.size 0 - 1 := by
  decide

theorem test_one :
    Nat.size 1 = 1 ∧ Nat.size (acceleratedStep 1) = 2 ∧
      2 ^ (Nat.size 1 + 1) = 3 * 1 + 1 := by
  decide

theorem test_three :
    Nat.size 3 = 2 ∧ Nat.size (acceleratedStep 3) = 3 ∧
      2 ^ (Nat.size 3 + 1) < 3 * 3 + 1 := by
  decide

theorem test_five :
    Nat.size 5 = 3 ∧ Nat.size (acceleratedStep 5) = 4 ∧
      2 ^ (Nat.size 5 + 1) = 3 * 5 + 1 := by
  decide

theorem test_nine :
    Nat.size 9 = 4 ∧ Nat.size (acceleratedStep 9) = 4 ∧
      3 * 9 + 1 < 2 ^ (Nat.size 9 + 1) := by
  decide

end CollatzLevel5BitLength

namespace CollatzLevel5Bounded

/-!
# Bounded accelerated orbits, binary windows, and explicit pigeonhole

This file is autonomous: it uses only `Mathlib` and proves no open Collatz
statement. `Nat.size` is the bit length, and `Nat.testBit` denotes ordinary
binary digits (not accelerated-orbit parity).
-/


open Function

/-- The Terras--Lagarias accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ := acceleratedStep^[m] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  norm_num [acceleratedStep]

/-- Zero is a fixed accelerated orbit, so it also tests the degenerate window. -/
theorem acceleratedOrbit_zero_start (m : ℕ) : acceleratedOrbit 0 m = 0 := by
  exact (show Function.IsFixedPt acceleratedStep 0 from acceleratedStep_zero).iterate m

/-- Ordinary boundedness of one accelerated orbit. -/
def OrbitBounded (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ m : ℕ, acceleratedOrbit n m ≤ B

/-- A uniform strict power-of-two bound on one accelerated orbit. -/
def PowerBounded (n : ℕ) : Prop :=
  ∃ L : ℕ, ∀ m : ℕ, acceleratedOrbit n m < 2 ^ L

/-- A uniform `Nat.size` bound on one accelerated orbit. -/
def SizeBounded (n : ℕ) : Prop :=
  ∃ L : ℕ, ∀ m : ℕ, Nat.size (acceleratedOrbit n m) ≤ L

/-- All ordinary binary digits outside one finite window vanish, uniformly
along the orbit. The window consists of positions `0, ..., L - 1`. -/
def FiniteBitSupport (n : ℕ) : Prop :=
  ∃ L : ℕ, ∀ m j : ℕ, L ≤ j → Nat.testBit (acceleratedOrbit n m) j = false

/-- For a single natural, a size bound and the corresponding power bound
use exactly the same parameter `L`; this includes `x = 0` and `L = 0`. -/
theorem size_le_iff_lt_twoPow (x L : ℕ) :
    Nat.size x ≤ L ↔ x < 2 ^ L :=
  Nat.size_le

/-- A natural is below `2^L` exactly when all its bits at positions at least
`L` are false. -/
theorem lt_twoPow_iff_testBit_window (x L : ℕ) :
    x < 2 ^ L ↔ ∀ j : ℕ, L ≤ j → Nat.testBit x j = false := by
  constructor
  · intro hx j hj
    apply Nat.testBit_eq_false_of_lt
    exact hx.trans_le (Nat.pow_le_pow_right (by omega) hj)
  · intro hx
    exact Nat.lt_pow_two_of_testBit x hx

/-- The single-point size/binary-window characterization. -/
theorem size_le_iff_testBit_window (x L : ℕ) :
    Nat.size x ≤ L ↔ ∀ j : ℕ, L ≤ j → Nat.testBit x j = false :=
  (size_le_iff_lt_twoPow x L).trans (lt_twoPow_iff_testBit_window x L)

/-- The power and size formulations have identical uniform bounds. -/
theorem powerBounded_iff_sizeBounded (n : ℕ) :
    PowerBounded n ↔ SizeBounded n := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => Nat.size_le.mpr (hL m)⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => Nat.size_le.mp (hL m)⟩

/-- The power and finite-support formulations have identical windows. -/
theorem powerBounded_iff_finiteBitSupport (n : ℕ) :
    PowerBounded n ↔ FiniteBitSupport n := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => (lt_twoPow_iff_testBit_window _ L).mp (hL m)⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => (lt_twoPow_iff_testBit_window _ L).mpr (hL m)⟩

/-- Ordinary boundedness is equivalent to a strict power-of-two bound. -/
theorem orbitBounded_iff_powerBounded (n : ℕ) :
    OrbitBounded n ↔ PowerBounded n := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, fun m => ?_⟩
    exact (hB m).trans_lt (by
      have h := Nat.lt_two_pow_self (n := B + 1)
      omega)
  · rintro ⟨L, hL⟩
    exact ⟨2 ^ L, fun m => (hL m).le⟩

/-- All four boundedness interfaces are equivalent, with explicit statements
rather than asymptotic notation. -/
theorem orbitBounded_iff_sizeBounded (n : ℕ) :
    OrbitBounded n ↔ SizeBounded n :=
  (orbitBounded_iff_powerBounded n).trans (powerBounded_iff_sizeBounded n)

theorem orbitBounded_iff_finiteBitSupport (n : ℕ) :
    OrbitBounded n ↔ FiniteBitSupport n :=
  (orbitBounded_iff_powerBounded n).trans (powerBounded_iff_finiteBitSupport n)

theorem sizeBounded_iff_finiteBitSupport (n : ℕ) :
    SizeBounded n ↔ FiniteBitSupport n :=
  (powerBounded_iff_sizeBounded n).symm.trans (powerBounded_iff_finiteBitSupport n)

/-- Concrete `L = 0` instance: zero has the empty binary-support window. -/
theorem zero_powerBounded : PowerBounded 0 := by
  refine ⟨0, fun m => ?_⟩
  simp [acceleratedOrbit_zero_start]

theorem zero_orbitBounded : OrbitBounded 0 :=
  (orbitBounded_iff_powerBounded 0).mpr zero_powerBounded

theorem zero_sizeBounded : SizeBounded 0 :=
  (powerBounded_iff_sizeBounded 0).mp zero_powerBounded

theorem zero_finiteBitSupport : FiniteBitSupport 0 :=
  (powerBounded_iff_finiteBitSupport 0).mp zero_powerBounded

/-- The zero window really does force every orbit value to be zero. -/
theorem orbit_eq_zero_of_lt_twoPow_zero {n : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ 0) (m : ℕ) :
    acceleratedOrbit n m = 0 := by
  simpa using h m

/-- At `L = 0`, the general positive-period conclusion specializes to a
period-one repetition at times zero and one. -/
theorem orbit_one_eq_zero_of_lt_twoPow_zero {n : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ 0) :
    acceleratedOrbit n 1 = acceleratedOrbit n 0 := by
  rw [orbit_eq_zero_of_lt_twoPow_zero h 1, orbit_eq_zero_of_lt_twoPow_zero h 0]

/-- Constructive finite pigeonhole for the first `2^L + 1` orbit values.
The collision is returned as Fin indices before being converted to ordered
natural indices below. -/
theorem exists_fin_orbit_collision {n L : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ L) :
    ∃ i j : Fin (2 ^ L + 1), i ≠ j ∧
      acceleratedOrbit n i.val = acceleratedOrbit n j.val := by
  let f : Fin (2 ^ L + 1) → Fin (2 ^ L) := fun i =>
    ⟨acceleratedOrbit n i.val, h i.val⟩
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  refine ⟨i, j, hij, ?_⟩
  exact congrArg Fin.val hf

/-- Ordered form of the explicit collision bound: both times are at most
`2^L`, and the later time is positive. -/
theorem exists_lt_orbit_eq_of_powerBounded {n L : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ L) :
    ∃ i j : ℕ, i < j ∧ j ≤ 2 ^ L ∧
      acceleratedOrbit n i = acceleratedOrbit n j := by
  obtain ⟨i, j, hij, heq⟩ := exists_fin_orbit_collision h
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · refine ⟨i.val, j.val, hijlt, ?_, heq⟩
    exact Nat.le_of_lt_succ j.isLt
  · refine ⟨j.val, i.val, hjilt, ?_, heq.symm⟩
    exact Nat.le_of_lt_succ i.isLt

/-- A strict orbit bound yields a positive-period point on the orbit, with
an exact bound on the end of its first period. No positivity hypothesis on
the point is needed: the theorem also covers the fixed zero orbit. -/
theorem exists_positive_period_of_powerBounded {n L : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ L) :
    ∃ i p : ℕ, 0 < p ∧ i + p ≤ 2 ^ L ∧
      acceleratedOrbit (acceleratedOrbit n i) p = acceleratedOrbit n i := by
  obtain ⟨i, j, hij, hj, heq⟩ := exists_lt_orbit_eq_of_powerBounded h
  refine ⟨i, j - i, by omega, by omega, ?_⟩
  change acceleratedStep^[i] n = acceleratedStep^[j] n at heq
  unfold acceleratedOrbit
  rw [← Function.iterate_add_apply]
  rw [show j - i + i = j by omega]
  exact heq.symm

/-- Packaged bounded-orbit version, retaining a power bound for the period. -/
theorem exists_positive_period_of_orbitBounded {n : ℕ} (hn : OrbitBounded n) :
    ∃ L i p : ℕ, 0 < p ∧ i + p ≤ 2 ^ L ∧
      acceleratedOrbit (acceleratedOrbit n i) p = acceleratedOrbit n i := by
  obtain ⟨L, hL⟩ := (orbitBounded_iff_powerBounded n).mp hn
  obtain ⟨i, p, hp, hip, hper⟩ := exists_positive_period_of_powerBounded hL
  exact ⟨L, i, p, hp, hip, hper⟩

/-- In the zero-window case the explicit period theorem recovers `i = 0`
and `p = 1`; the separate theorem above also proves the resulting equality
without inspecting the witnesses. -/
theorem zero_witness_of_positive_period_bound {i p : ℕ}
    (hp : 0 < p) (hip : i + p ≤ 2 ^ 0) : i = 0 ∧ p = 1 := by
  norm_num at hip
  omega
end CollatzLevel5Bounded

namespace CollatzLevel5Coherent
/-!
# Coherent residue stabilization and bounded binary orbits

The stabilization predicate is the one used by Level 4. For a diagonal
natural point it is exactly a power-of-two height bound, hence it is also
exactly the finite binary-support window. No dynamical bound is asserted.
-/



/-- Coherent 2-adic integers, with all downward projection laws. -/
structure Coherent2AdicInt where
  residue : (k : ℕ) → ZMod (2 ^ k)
  coherent : ∀ {k l : ℕ}, (h : k ≤ l) →
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ k)) (residue l) = residue k

/-- Canonical diagonal natural image. -/
def natTo2Adic (n : ℕ) : Coherent2AdicInt where
  residue _ := n
  coherent h := by
    exact map_natCast (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ _))) n

@[simp] theorem natTo2Adic_residue (n k : ℕ) :
    (natTo2Adic n).residue k = (n : ZMod (2 ^ k)) := rfl

/-- Level-4 stabilization of least nonnegative representatives from `L`. -/
def StabilizesFrom (z : Coherent2AdicInt) (L : ℕ) : Prop :=
  ∀ k : ℕ, L ≤ k → (z.residue k).val = (z.residue L).val

/-- Existence of a level from which the high representatives stabilize. -/
def HighBitStabilization (z : Coherent2AdicInt) : Prop :=
  ∃ L : ℕ, StabilizesFrom z L

/-- The finitary-program predicate, in exactly its stabilization form. -/
abbrev IsFinitaryProgram (z : Coherent2AdicInt) : Prop := HighBitStabilization z

/-- The accelerated orbit, reused from the bounded-support component. -/
abbrev acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ :=
  CollatzLevel5Bounded.acceleratedOrbit n m

/-- On a diagonal natural, stabilization from `L` is exactly `x < 2^L`.
The converse direction uses the level `Nat.size x`, not merely `L + 1`. -/
theorem stabilizesFrom_natTo2Adic_iff_lt_twoPow (x L : ℕ) :
    StabilizesFrom (natTo2Adic x) L ↔ x < 2 ^ L := by
  constructor
  · intro h
    by_contra hx
    have hge : 2 ^ L ≤ x := by omega
    have hLs : L < Nat.size x := Nat.lt_size.mpr hge
    have heq := h (Nat.size x) (Nat.le_of_lt hLs)
    change (x : ZMod (2 ^ Nat.size x)).val = (x : ZMod (2 ^ L)).val at heq
    rw [ZMod.val_natCast, ZMod.val_natCast] at heq
    have hleft : x % 2 ^ Nat.size x = x := Nat.mod_eq_of_lt (Nat.lt_size_self x)
    have hright : x % 2 ^ L < 2 ^ L := Nat.mod_lt _ (by positivity)
    omega
  · intro hx k hk
    change (x : ZMod (2 ^ k)).val = (x : ZMod (2 ^ L)).val
    rw [ZMod.val_natCast, ZMod.val_natCast]
    have hklt : x < 2 ^ k := hx.trans_le (Nat.pow_le_pow_right (by omega) hk)
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hklt]

/-- Every diagonal natural is finitary, with its own bit length as an explicit
threshold. Thus stabilization alone cannot yield a uniform effective rank. -/
theorem isFinitaryProgram_natTo2Adic (x : ℕ) :
    IsFinitaryProgram (natTo2Adic x) := by
  exact ⟨Nat.size x, (stabilizesFrom_natTo2Adic_iff_lt_twoPow x (Nat.size x)).mpr
    (Nat.lt_size_self x)⟩

/-- A single finiteness threshold is equivalent to a finite binary window. -/
theorem stabilizesFrom_natTo2Adic_iff_testBit_window (x L : ℕ) :
    StabilizesFrom (natTo2Adic x) L ↔
      ∀ j : ℕ, L ≤ j → Nat.testBit x j = false :=
  (stabilizesFrom_natTo2Adic_iff_lt_twoPow x L).trans
    (CollatzLevel5Bounded.lt_twoPow_iff_testBit_window x L)

/-- Uniform stabilization of every coherent natural image along one orbit. -/
def OrbitHighBitStabilization (n : ℕ) : Prop :=
  ∃ L : ℕ, ∀ m : ℕ, StabilizesFrom (natTo2Adic (acceleratedOrbit n m)) L

/-- [P] Exact coherent-stabilization/bounded-orbit equivalence. -/
theorem orbitBounded_iff_orbitHighBitStabilization (n : ℕ) :
    CollatzLevel5Bounded.OrbitBounded n ↔ OrbitHighBitStabilization n := by
  rw [CollatzLevel5Bounded.orbitBounded_iff_powerBounded]
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => (stabilizesFrom_natTo2Adic_iff_lt_twoPow _ L).mpr (hL m)⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => (stabilizesFrom_natTo2Adic_iff_lt_twoPow _ L).mp (hL m)⟩

/-- In particular, uniform stabilization and the finite bit-support window
are two presentations of the same combinatorial bound. -/
theorem orbitHighBitStabilization_iff_finiteBitSupport (n : ℕ) :
    OrbitHighBitStabilization n ↔ CollatzLevel5Bounded.FiniteBitSupport n := by
  rw [← orbitBounded_iff_orbitHighBitStabilization]
  exact CollatzLevel5Bounded.orbitBounded_iff_finiteBitSupport n

end CollatzLevel5Coherent

namespace CollatzLevel5Periodic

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

namespace CollatzFrontierReduction
/-!
# Level 6 / Level 7 frontier-reduction architecture

This autonomous component defines the open Level 6 inputs and the positive
Level 7 conclusion. It proves only conditional reductions. In particular,
finite-prefix rigidity, Lyapunov descent, and exclusion of nontrivial positive
cycles remain fields of `Level6`; none is asserted unconditionally.

The finite repetition interface is the small deterministic argument already
verified in `Collatz/Level4_2AdicFinitaryBridge/work/components/
ConditionalClosure.lean`. The new work here is the explicit positive-time
`StrictDescent` interface, its well-founded boundedness consequence, and the
Level 6 / Level 7 packaging. Ordinary binary digits play no role: the
frequency below is the accelerated-orbit odd-parity Cesàro frequency.
-/



open Filter Function

/-- The Terras--Lagarias accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ := acceleratedStep^[m] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n m : ℕ) :
    acceleratedOrbit n (m + 1) = acceleratedStep (acceleratedOrbit n m) := by
  exact Function.iterate_succ_apply' acceleratedStep m n

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- Number of odd terms among the first `N` accelerated iterates. -/
def oddCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (acceleratedOrbit n k) = true then 1 else 0

/-- The finite Cesàro mean of the accelerated parity observable. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The logarithmic threshold used by the preceding levels. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- The upper accelerated odd-parity Cesàro frequency is below `θ`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < θ

/-- [H] Finite-prefix rigidity interface; this is not a proved assertion. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

/-- [H] The separate open implication from low upper frequency to actual
positive-time strict descent. -/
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

/-- [H] Every positive periodic point belongs to the trivial two-cycle. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Actual strict descent at a strictly positive time. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- Small copied finite-orbit interface: boundedness gives ordered repetition. -/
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
orbit to reach `1`. Positivity of the whole forward orbit is essential. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  rcases hcycles (T^[i] n) ⟨hi, p, hp, hper⟩ with hone | htwo'
  · exact ⟨i, hone⟩
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', htwo']
    exact htwo

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- Reaching a point with bounded orbit bounds the whole orbit, including
its finite prefix. -/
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

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Every accelerated iterate of a positive input is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 < acceleratedOrbit n m := by
  exact iterate_pos (fun _ h => acceleratedStep_pos h) hn m

/-- The zero orbit is fixed; it is deliberately outside `Level7`. -/
theorem acceleratedOrbit_zero_start (m : ℕ) : acceleratedOrbit 0 m = 0 := by
  exact (show Function.IsFixedPt acceleratedStep 0 from acceleratedStep_zero).iterate m

/-- The trivial cycle based at `1` has period two. -/
theorem positivePeriodicPoint_one : PositivePeriodicPoint acceleratedStep 1 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The other representative of the trivial two-cycle. -/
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

/-- Well-founded descent gives boundedness. The descent time is explicitly
positive; no frequency inequality is converted into descent here. -/
theorem boundedOrbit_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1) (hdesc : StrictDescent T) :
    EveryPositiveOrbitBounded T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        rw [hdecomp, Function.iterate_add_apply]
        exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Conditional boundedness for the accelerated map from strict descent. -/
theorem collatz_bounded_of_strictDescent (hdesc : StrictDescent acceleratedStep) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded hdesc

/-- Rigidity and the separate Lyapunov interface yield positive-time strict
 descent. The second input is indispensable and remains explicit. -/
theorem strictDescent_of_rigidity_and_lyapunov
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : StrictDescent acceleratedStep := by
  intro n hn
  obtain ⟨N, hN, hdesc⟩ := hD n hn (hR.below_threshold n hn)
  exact ⟨N, by omega, hdesc⟩

/-- Conditional boundedness with both open interfaces visible. -/
theorem collatz_bounded_of_diophantine_rigidity_and_descent
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact collatz_bounded_of_strictDescent
    (strictDescent_of_rigidity_and_lyapunov hR hD)

/-- Deterministic closure from boundedness and positive-cycle exclusion. -/
theorem reachesOne_of_bounded_positive_orbits
    (hb : EveryPositiveOrbitBounded acceleratedStep)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) hn (hb n hn) hcycles acceleratedStep_two

/-- [H] Level 6 package. Every field is an open hypothesis, not a theorem.
Rigidity and Lyapunov descent already give positive-time strict descent and
hence `Level7` by well-founded induction, without using the cycle field.
Conversely, `Level7` supplies Lyapunov descent and trivial-cycle exclusion.
Thus the whole package is logically equivalent to
`DiophantineFinitePrefixRigidity ∧ Level7`; it is not an independently weaker
penultimate assumption. -/
structure Level6 : Prop where
  finitePrefixRigidity : DiophantineFinitePrefixRigidity
  positiveCycleExclusion : OnlyTrivialPositiveCycles acceleratedStep
  lyapunovDescent : LyapunovDescentHypothesis

/-- Level 7 is exactly positive finite-time arrival at `1`: no rigidity,
carry, cycle-exclusion or Baker hypothesis is included in the conclusion.
Under fixed finite-prefix rigidity, `LyapunovDescentHypothesis` is equivalent
to this statement; `Level6` is correspondingly equivalent to rigidity plus
`Level7`. -/
def Level7 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Level 6 supplies boundedness of every positive accelerated orbit. -/
theorem level6_bounded (h : Level6) : EveryPositiveOrbitBounded acceleratedStep :=
  collatz_bounded_of_diophantine_rigidity_and_descent
    h.finitePrefixRigidity h.lyapunovDescent

/-- Under positive-cycle exclusion, global boundedness and Level 7 are
actually equivalent. The reverse implication uses boundedness of `1 ↔ 2`. -/
theorem everyPositiveBounded_iff_level7
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    EveryPositiveOrbitBounded acceleratedStep ↔ Level7 := by
  constructor
  · intro hb n hn
    exact reachesOne_of_bounded_positive_orbits hb hcycles n (by omega)
  · intro h n hn
    exact boundedOrbit_of_reachesOne (h n hn)

/-- **Conditional Level 6 implies Level 7.** No open Level 6 field is proved. -/
theorem level6_implies_level7 (h : Level6) : Level7 := by
  exact (everyPositiveBounded_iff_level7 h.positiveCycleExclusion).mp
    (level6_bounded h)

/-- Unpackaged form convenient for integration with earlier components. -/
theorem level7_of_rigidity_and_lyapunov_and_cycles
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) : Level7 := by
  exact level6_implies_level7 ⟨hR, hcycles, hD⟩

/-- Reaching `1` is immediate from `1`, at time zero. -/
theorem reachesOne_one : ReachesOne acceleratedStep 1 := ⟨0, rfl⟩

/-- Reaching `1` from `2` takes one accelerated step. -/
theorem reachesOne_two : ReachesOne acceleratedStep 2 := by
  exact ⟨1, acceleratedStep_two⟩

/-- The fixed zero orbit never reaches `1`, showing why Level 7 is positive-only. -/
theorem zero_never_reachesOne : ¬ ReachesOne acceleratedStep 0 := by
  rintro ⟨k, hk⟩
  change acceleratedOrbit 0 k = 1 at hk
  rw [acceleratedOrbit_zero_start] at hk
  norm_num at hk
end CollatzFrontierReduction

namespace CollatzFrontierReduction
/-!
# Refined carry obstruction and exact frontier reductions

This integration keeps the unique interfaces and countermodels from direction C
and reuses the already verified Level 6 deterministic closure.
-/


open Filter Function
open scoped Topology BigOperators


def oddCountOn (T : ℕ → ℕ) (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (T^[k] n) = true then 1 else 0

/-- The finite Cesàro mean for an arbitrary deterministic orbit. -/
noncomputable def cesaroMeanOn (T : ℕ → ℕ) (n : ℕ) (N : ℕ) : ℝ :=
  (oddCountOn T n N : ℝ) / (N : ℝ)

def HasOddFrequencyLimSupBelowOn (T : ℕ → ℕ) (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMeanOn T n N) atTop < θ

def HasPositiveTimeDescent (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ T^[N] n < n

def NontrivialPositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  PositivePeriodicPoint T x ∧ x ≠ 1 ∧ x ≠ 2

theorem onlyTrivialPositiveCycles_iff_no_nontrivial (T : ℕ → ℕ) :
    OnlyTrivialPositiveCycles T ↔ ∀ x : ℕ, ¬ NontrivialPositivePeriodicPoint T x := by
  constructor
  · intro h x hx
    rcases h x hx.1 with hx1 | hx2
    · exact hx.2.1 hx1
    · exact hx.2.2 hx2
  · intro h x hx
    by_cases hx1 : x = 1
    · exact Or.inl hx1
    by_cases hx2 : x = 2
    · exact Or.inr hx2
    exact (h x ⟨hx, hx1, hx2⟩).elim

/-! ## The refined carry interface and its exact projections -/

/-- The refined obstruction explicitly combines accelerated odd **limsup**
control with positive-cycle exclusion. Its first field is not about ordinary
binary digits and its second field is not a frequency statement. -/
structure RefinedFinitaryCarryObstruction : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit
  onlyTrivialCycles : OnlyTrivialPositiveCycles acceleratedStep

/-- The refined obstruction is exactly rigidity together with cycle exclusion. -/
theorem refinedCarry_iff_rigidity_and_cycles :
    RefinedFinitaryCarryObstruction ↔
      DiophantineFinitePrefixRigidity ∧ OnlyTrivialPositiveCycles acceleratedStep := by
  constructor
  · intro h
    exact ⟨⟨h.below_threshold⟩, h.onlyTrivialCycles⟩
  · rintro ⟨hR, hC⟩
    exact { below_threshold := hR.below_threshold, onlyTrivialCycles := hC }

/-- First projection of the refined obstruction. -/
theorem refinedCarry_rigidity_projection
    (hF : RefinedFinitaryCarryObstruction) : DiophantineFinitePrefixRigidity :=
  ⟨hF.below_threshold⟩

/-- Second projection of the refined obstruction. -/
theorem refinedCarry_cycle_projection
    (hF : RefinedFinitaryCarryObstruction) :
    OnlyTrivialPositiveCycles acceleratedStep :=
  hF.onlyTrivialCycles

/-- The two fields can be injected separately into the refined interface. -/
theorem refinedCarry_of_rigidity_and_cycles
    (hR : DiophantineFinitePrefixRigidity)
    (hC : OnlyTrivialPositiveCycles acceleratedStep) :
    RefinedFinitaryCarryObstruction :=
  refinedCarry_iff_rigidity_and_cycles.mpr ⟨hR, hC⟩

/-- The refined obstruction is also exactly rigidity together with the
absence of nontrivial positive periodic points. -/
theorem refinedCarry_iff_rigidity_and_no_nontrivial_cycles :
    RefinedFinitaryCarryObstruction ↔
      DiophantineFinitePrefixRigidity ∧
        ∀ x : ℕ, ¬ NontrivialPositivePeriodicPoint acceleratedStep x := by
  rw [refinedCarry_iff_rigidity_and_cycles,
    onlyTrivialPositiveCycles_iff_no_nontrivial]

/-- The packaged remaining input: refined carry control plus the separate
Lyapunov implication. -/
structure RefinedCarryLyapunovInput : Prop where
  refinedCarry : RefinedFinitaryCarryObstruction
  lyapunovDescent : LyapunovDescentHypothesis

/-- Packaging the two inputs is logically inert. -/
theorem refinedCarry_and_lyapunov_iff_input :
    RefinedFinitaryCarryObstruction ∧ LyapunovDescentHypothesis ↔
      RefinedCarryLyapunovInput := by
  constructor
  · rintro ⟨hF, hD⟩
    exact ⟨hF, hD⟩
  · intro h
    exact ⟨h.refinedCarry, h.lyapunovDescent⟩

/-- The missing implication, isolated explicitly rather than asserted. -/
def RefinedCarryDescentBridge : Prop :=
  RefinedFinitaryCarryObstruction → LyapunovDescentHypothesis

/-- The same two-field interface for arbitrary deterministic dynamics. -/
def RefinedFinitaryCarryObstructionOn (T : ℕ → ℕ) (θ : ℝ) : Prop :=
  (∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelowOn T n θ) ∧
    OnlyTrivialPositiveCycles T

/-- The Lyapunov implication for arbitrary deterministic dynamics. -/
def LyapunovDescentHypothesisOn (T : ℕ → ℕ) (θ : ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelowOn T n θ →
    HasPositiveTimeDescent T n

/-- The generic refined interface specializes to the accelerated interface. -/
theorem refinedCarryOn_accelerated_iff :
    RefinedFinitaryCarryObstructionOn acceleratedStep thetaCrit ↔
      RefinedFinitaryCarryObstruction := by
  constructor
  · rintro ⟨hlow, hcycle⟩
    exact ⟨hlow, hcycle⟩
  · intro h
    exact ⟨h.below_threshold, h.onlyTrivialCycles⟩

/-- The generic Lyapunov interface is definitionally the accelerated one. -/
theorem lyapunovOn_accelerated_iff :
    LyapunovDescentHypothesisOn acceleratedStep thetaCrit ↔
      LyapunovDescentHypothesis := Iff.rfl


/-- The refined carry/Lyapunov package is exactly the Level 6 package. -/
theorem refinedCarryLyapunovInput_iff_level6 :
    RefinedCarryLyapunovInput ↔ Level6 := by
  constructor
  · intro h
    exact ⟨refinedCarry_rigidity_projection h.refinedCarry,
      refinedCarry_cycle_projection h.refinedCarry, h.lyapunovDescent⟩
  · intro h
    exact ⟨⟨h.finitePrefixRigidity.below_threshold, h.positiveCycleExclusion⟩,
      h.lyapunovDescent⟩

/-- Refined carry supplies the premise of Lyapunov, not Lyapunov itself. -/
theorem strictDescent_of_refinedCarry_and_lyapunov
    (hF : RefinedFinitaryCarryObstruction)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 1 < n → HasPositiveTimeDescent acceleratedStep n := by
  intro n hn
  obtain ⟨N, hN, hdesc⟩ := hD n hn (hF.below_threshold n hn)
  exact ⟨N, hN, hdesc⟩

/-- Conditional boundedness with only the two refined inputs visible. -/
theorem collatz_bounded_of_refinedCarry_and_lyapunov
    (hF : RefinedFinitaryCarryObstruction)
    (hD : LyapunovDescentHypothesis) :
    EveryPositiveOrbitBounded acceleratedStep :=
  collatz_bounded_of_diophantine_rigidity_and_descent
    (refinedCarry_rigidity_projection hF) hD

/-- Main conditional reduction, reusing the verified Level 6 implication. -/
theorem reachesOne_of_refinedCarry_and_lyapunov
    (hF : RefinedFinitaryCarryObstruction)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  have h6 : Level6 := refinedCarryLyapunovInput_iff_level6.mp ⟨hF, hD⟩
  intro n hn
  exact level6_implies_level7 h6 n (by omega)

/-- Packaged form of the main conditional reduction. -/
theorem reachesOne_of_refinedCarryLyapunovInput
    (h : RefinedCarryLyapunovInput) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n :=
  reachesOne_of_refinedCarry_and_lyapunov h.refinedCarry h.lyapunovDescent

/-- The missing bridge remains an explicit argument. -/
theorem reachesOne_of_refinedCarry_and_descentBridge
    (hF : RefinedFinitaryCarryObstruction)
    (hbridge : RefinedCarryDescentBridge) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n :=
  reachesOne_of_refinedCarry_and_lyapunov hF (hbridge hF)

/-- Under refined carry control, reaching one is equivalent to boundedness. -/
theorem reachesOne_iff_bounded_of_refinedCarry
    (hF : RefinedFinitaryCarryObstruction) :
    (∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) ↔
      EveryPositiveOrbitBounded acceleratedStep := by
  constructor
  · intro h n hn
    exact boundedOrbit_of_reachesOne (h n hn)
  · intro h n hn
    exact reachesOne_of_bounded_positive_orbits h hF.onlyTrivialCycles n (by omega)


/-- Every forward value in the accelerated orbit of `1` is `1` or `2`. -/
theorem accelerated_orbit_one_eq_one_or_two (k : ℕ) :
    acceleratedStep^[k] 1 = 1 ∨ acceleratedStep^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hone | htwo
      · rw [hone, acceleratedStep_one]
        exact Or.inr rfl
      · rw [htwo, acceleratedStep_two]
        exact Or.inl rfl

/-- Global reaching-one implies the separate Lyapunov interface: for `n > 1`,
the hitting time of `1` is positive and is itself a strict-descent witness. -/
theorem lyapunov_of_reachesOne
    (hconv : ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) :
    LyapunovDescentHypothesis := by
  intro n hn _hfreq
  obtain ⟨N, hN⟩ := hconv n (by omega)
  have hNpos : 0 < N := by
    by_contra h
    have hNz : N = 0 := by omega
    subst N
    simp at hN
    omega
  refine ⟨N, by omega, ?_⟩
  change acceleratedStep^[N] n < n
  rw [hN]
  omega

/-- Global reaching-one also forces positive-cycle exclusion.  A periodic
point whose orbit reaches `1` is itself on the forward orbit of `1`, which
contains only `1` and `2`. -/
theorem onlyTrivialPositiveCycles_of_reachesOne
    (hconv : ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  obtain ⟨k, hk⟩ := hconv x hx.1
  obtain ⟨p, hp, hper⟩ := hx.2
  have hkp : k ≤ (k + 1) * p := by
    calc
      k = k * 1 := by simp
      _ ≤ k * p := Nat.mul_le_mul_left k hp
      _ ≤ (k + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hmul : acceleratedStep^[(k + 1) * p] x = x := by
    have hmod := Function.IsPeriodicPt.iterate_mod_apply
      (show Function.IsPeriodicPt acceleratedStep p x from hper) ((k + 1) * p)
    simpa using hmod.symm
  have hxiter : acceleratedStep^[(k + 1) * p - k] 1 = x := by
    calc
      acceleratedStep^[(k + 1) * p - k] 1 =
          acceleratedStep^[(k + 1) * p - k] (acceleratedStep^[k] x) :=
        congrArg (acceleratedStep^[(k + 1) * p - k]) hk.symm
      _ = acceleratedStep^[((k + 1) * p - k) + k] x :=
        (Function.iterate_add_apply acceleratedStep ((k + 1) * p - k) k x).symm
      _ = acceleratedStep^[(k + 1) * p] x := by
        rw [show ((k + 1) * p - k) + k = (k + 1) * p by omega]
      _ = x := hmul
  have hmem := accelerated_orbit_one_eq_one_or_two ((k + 1) * p - k)
  rw [hxiter] at hmem
  exact hmem

/-- For the accelerated map, global reaching-one is exactly global
boundedness together with positive-cycle exclusion. -/
theorem reachesOne_iff_bounded_and_cycles :
    (∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) ↔
      EveryPositiveOrbitBounded acceleratedStep ∧
        OnlyTrivialPositiveCycles acceleratedStep := by
  constructor
  · intro hconv
    refine ⟨fun n hn => boundedOrbit_of_reachesOne (hconv n hn), ?_⟩
    exact onlyTrivialPositiveCycles_of_reachesOne hconv
  · rintro ⟨hb, hcycle⟩ n hn
    exact reachesOne_of_boundedOrbit
      (fun _ hm => acceleratedStep_pos hm) hn (hb n hn) hcycle acceleratedStep_two

/-- Zero is a positive-period fixed point outside the two permitted values.
This is why `PositivePeriodicPoint` and the carry interface must be restricted
to positive naturals. -/

theorem zero_is_nontrivial_periodic_without_positivity :
    (∃ p : ℕ, 0 < p ∧ acceleratedStep^[p] 0 = 0) ∧ 0 ≠ 1 ∧ 0 ≠ 2 := by
  refine ⟨⟨1, by norm_num, ?_⟩, by norm_num, by norm_num⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

def skipTwoDynamics (n : ℕ) : ℕ := n + 2

@[simp] theorem iterate_skipTwoDynamics (n k : ℕ) :
    skipTwoDynamics^[k] n = n + 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [skipTwoDynamics]
      omega

/-- Iteration by two preserves parity. -/
theorem skipTwoDynamics_parity (n k : ℕ) :
    (skipTwoDynamics^[k] n) % 2 = n % 2 := by
  rw [iterate_skipTwoDynamics]
  omega

/-- The two-step dynamics has no positive periodic point at all. -/
theorem skipTwoDynamics_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles skipTwoDynamics := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  rw [iterate_skipTwoDynamics] at hper
  omega

/-- The two-step dynamics never descends, at positive time or otherwise. -/
theorem skipTwoDynamics_no_descent (n : ℕ) :
    ¬ HasPositiveTimeDescent skipTwoDynamics n := by
  rintro ⟨N, _hN, hdesc⟩
  rw [iterate_skipTwoDynamics] at hdesc
  omega

@[simp] theorem skipTwoDynamics_oddCount_two (N : ℕ) :
    oddCountOn skipTwoDynamics 2 N = 0 := by
  unfold oddCountOn oddBit
  simp

@[simp] theorem skipTwoDynamics_cesaroMean_two (N : ℕ) :
    cesaroMeanOn skipTwoDynamics 2 N = 0 := by
  simp [cesaroMeanOn]

/-- The even two-step orbit has upper odd frequency zero. -/
theorem skipTwoDynamics_limsup_two :
    limsup (fun N => cesaroMeanOn skipTwoDynamics 2 N) atTop = 0 := by
  have h : Tendsto (fun N => cesaroMeanOn skipTwoDynamics 2 N) atTop (nhds 0) := by
    simpa only [skipTwoDynamics_cesaroMean_two] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  exact h.limsup_eq

/-- The logarithmic critical threshold is strictly positive. -/
theorem thetaCrit_pos : 0 < thetaCrit := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- The even two-step orbit satisfies the actual low-frequency predicate. -/
theorem skipTwoDynamics_low_frequency_two :
    HasOddFrequencyLimSupBelowOn skipTwoDynamics 2 thetaCrit := by
  rw [HasOddFrequencyLimSupBelowOn, skipTwoDynamics_limsup_two]
  exact thetaCrit_pos

/-- Low accelerated-orbit odd `limsup` and complete positive-cycle exclusion
do not, for arbitrary deterministic dynamics, imply positive-time descent. -/
theorem low_frequency_and_cycle_exclusion_do_not_imply_descent :
    HasOddFrequencyLimSupBelowOn skipTwoDynamics 2 thetaCrit ∧
      OnlyTrivialPositiveCycles skipTwoDynamics ∧
      ¬ HasPositiveTimeDescent skipTwoDynamics 2 :=
  ⟨skipTwoDynamics_low_frequency_two, skipTwoDynamics_onlyTrivialPositiveCycles,
    skipTwoDynamics_no_descent 2⟩

/-! ## The full generic refined schema still does not give descent

The strictly increasing map `n ↦ 2*n+2` has no positive periodic point.  Every
positive-time value is even, so at most the time-zero term can be odd.  Hence
**every** orbit has odd Cesàro frequency zero.  It therefore satisfies the
whole generic refined carry interface at the actual `thetaCrit`, while its
Lyapunov interface is false.  This countermodel concerns arbitrary dynamics;
it does not refute any hypothesis specialized to accelerated Collatz.
-/

/-- An affine strictly increasing map whose positive-time values are even. -/
def doubleShiftDynamics (n : ℕ) : ℕ := 2 * n + 2

/-- An explicit linear lower bound for its iterates. -/
theorem le_iterate_doubleShiftDynamics (n k : ℕ) :
    n + k ≤ doubleShiftDynamics^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      change n + (k + 1) ≤ 2 * (doubleShiftDynamics^[k] n) + 2
      omega

/-- The affine countermodel has no positive periodic point. -/
theorem doubleShiftDynamics_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles doubleShiftDynamics := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  have hbound := le_iterate_doubleShiftDynamics x p
  rw [hper] at hbound
  omega

/-- The affine countermodel has no positive-time descent. -/
theorem doubleShiftDynamics_no_descent (n : ℕ) :
    ¬ HasPositiveTimeDescent doubleShiftDynamics n := by
  rintro ⟨N, hN, hdesc⟩
  have hbound := le_iterate_doubleShiftDynamics n N
  omega

/-- Every positive-time value of the affine countermodel is even. -/
theorem doubleShiftDynamics_iterate_even (n k : ℕ) :
    (doubleShiftDynamics^[k + 1] n) % 2 = 0 := by
  rw [Function.iterate_succ_apply']
  unfold doubleShiftDynamics
  omega

/-- For a nonempty prefix, the only possible odd term is at time zero. -/
theorem doubleShiftDynamics_oddCount_of_pos {n N : ℕ} (hN : 0 < N) :
    oddCountOn doubleShiftDynamics n N = if n % 2 = 1 then 1 else 0 := by
  unfold oddCountOn oddBit
  by_cases hn : n % 2 = 1
  · rw [if_pos hn]
    rw [Finset.sum_eq_single 0]
    · simp [hn]
    · intro b _hb hb0
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega)
      have heven := doubleShiftDynamics_iterate_even n j
      rw [heven]
      norm_num
    · intro h
      exact False.elim (h (Finset.mem_range.mpr hN))
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro k _hk
    cases k with
    | zero => simp [hn]
    | succ k =>
        have heven := doubleShiftDynamics_iterate_even n k
        rw [heven]
        norm_num

/-- The affine countermodel's positive Cesàro prefixes are either `1/N` or
zero, according to the parity of the initial value. -/
theorem doubleShiftDynamics_cesaroMean_of_pos {n N : ℕ} (hN : 0 < N) :
    cesaroMeanOn doubleShiftDynamics n N =
      if n % 2 = 1 then 1 / (N : ℝ) else 0 := by
  unfold cesaroMeanOn
  rw [doubleShiftDynamics_oddCount_of_pos hN]
  by_cases hn : n % 2 = 1 <;> simp [hn]

/-- Every affine-countermodel orbit has zero odd Cesàro frequency. -/
theorem doubleShiftDynamics_tendsto_zero (n : ℕ) :
    Tendsto (fun N => cesaroMeanOn doubleShiftDynamics n N) atTop (nhds 0) := by
  by_cases hn : n % 2 = 1
  · refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [doubleShiftDynamics_cesaroMean_of_pos hN, if_pos hn]
  · refine (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [doubleShiftDynamics_cesaroMean_of_pos hN, if_neg hn]

/-- Every affine-countermodel orbit has upper odd frequency zero. -/
theorem doubleShiftDynamics_limsup_zero (n : ℕ) :
    limsup (fun N => cesaroMeanOn doubleShiftDynamics n N) atTop = 0 :=
  (doubleShiftDynamics_tendsto_zero n).limsup_eq

/-- The full generic refined interface holds for the affine countermodel at
exactly the same logarithmic threshold. -/
theorem doubleShiftDynamics_refinedCarry :
    RefinedFinitaryCarryObstructionOn doubleShiftDynamics thetaCrit := by
  refine ⟨?_, doubleShiftDynamics_onlyTrivialPositiveCycles⟩
  intro n _hn
  rw [HasOddFrequencyLimSupBelowOn, doubleShiftDynamics_limsup_zero]
  exact thetaCrit_pos

/-- The corresponding Lyapunov interface is false for the affine countermodel. -/
theorem doubleShiftDynamics_not_lyapunov :
    ¬ LyapunovDescentHypothesisOn doubleShiftDynamics thetaCrit := by
  intro hD
  have hlow : HasOddFrequencyLimSupBelowOn doubleShiftDynamics 2 thetaCrit := by
    rw [HasOddFrequencyLimSupBelowOn, doubleShiftDynamics_limsup_zero]
    exact thetaCrit_pos
  exact doubleShiftDynamics_no_descent 2 (hD 2 (by norm_num) hlow)

/-- Even all fields of the generic refined carry schema do not logically
supply Lyapunov descent. -/
theorem refinedCarry_does_not_supply_lyapunov_in_general :
    RefinedFinitaryCarryObstructionOn doubleShiftDynamics thetaCrit ∧
      ¬ LyapunovDescentHypothesisOn doubleShiftDynamics thetaCrit :=
  ⟨doubleShiftDynamics_refinedCarry, doubleShiftDynamics_not_lyapunov⟩

/-! ## Ordinary binary support is not accelerated parity

At starting value `1`, the ordinary binary word has one nonzero digit, so its
Cesàro means tend to zero. The odd two-step orbit `1, 3, 5, …` has Cesàro
means eventually equal to one. This concrete separation blocks any
observable-agnostic identification of ordinary binary carry control with
accelerated-parity rigidity. It does not assert high frequency for an actual
accelerated Collatz orbit.
-/

/-- The critical threshold is strictly below one. -/
theorem thetaCrit_lt_one : thetaCrit < 1 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [thetaCrit, div_lt_one hlog3]
  exact Real.log_lt_log (by norm_num) (by norm_num)

@[simp] theorem skipTwoDynamics_oddCount_one (N : ℕ) :
    oddCountOn skipTwoDynamics 1 N = N := by
  unfold oddCountOn oddBit
  simp

/-- For positive prefix lengths, every odd two-step Cesàro mean is one. -/
theorem skipTwoDynamics_cesaroMean_one_of_pos {N : ℕ} (hN : 0 < N) :
    cesaroMeanOn skipTwoDynamics 1 N = 1 := by
  unfold cesaroMeanOn
  rw [skipTwoDynamics_oddCount_one]
  exact div_self (by exact_mod_cast (Nat.ne_of_gt hN))

/-- The odd two-step Cesàro means tend to one; the value at prefix length zero
is irrelevant. -/
theorem skipTwoDynamics_tendsto_one :
    Tendsto (fun N => cesaroMeanOn skipTwoDynamics 1 N) atTop (nhds 1) := by
  apply Filter.EventuallyEq.tendsto
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact skipTwoDynamics_cesaroMean_one_of_pos hN

/-- The odd two-step orbit has upper odd frequency one. -/
theorem skipTwoDynamics_limsup_one :
    limsup (fun N => cesaroMeanOn skipTwoDynamics 1 N) atTop = 1 :=
  skipTwoDynamics_tendsto_one.limsup_eq

/-- The odd two-step orbit is not below the critical accelerated threshold. -/
theorem skipTwoDynamics_not_low_frequency_one :
    ¬ HasOddFrequencyLimSupBelowOn skipTwoDynamics 1 thetaCrit := by
  rw [HasOddFrequencyLimSupBelowOn, skipTwoDynamics_limsup_one]
  exact not_lt_of_ge thetaCrit_lt_one.le

/-- Number of nonzero ordinary base-two digits in a finite index prefix. -/
def binaryCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if n.testBit k = true then 1 else 0

/-- Cesàro mean of the ordinary binary digits of a fixed natural. -/
noncomputable def binaryCesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (binaryCount n N : ℝ) / (N : ℝ)

/-- Low upper frequency of the ordinary binary digits. -/
def HasBinaryFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => binaryCesaroMean n N) atTop < θ

/-- Every nonempty prefix of the binary word of `1` has exactly one nonzero
bit, namely the bit at index zero. -/
theorem binaryCount_one {N : ℕ} (hN : 0 < N) : binaryCount 1 N = 1 := by
  unfold binaryCount
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _hb hb0
    have hb1 : 1 ≤ b := by omega
    rw [show Nat.testBit 1 b = false from Nat.testBit_eq_false_of_lt
      (Nat.one_lt_two_pow_iff.mpr (by omega))]
    simp
  · intro h
    exact False.elim (h (Finset.mem_range.mpr hN))

/-- The binary Cesàro means of `1` are `1/N` for positive `N`. -/
theorem binaryCesaroMean_one_of_pos {N : ℕ} (hN : 0 < N) :
    binaryCesaroMean 1 N = 1 / (N : ℝ) := by
  unfold binaryCesaroMean
  rw [binaryCount_one hN]
  norm_num

/-- The ordinary binary frequency of the fixed natural `1` tends to zero. -/
theorem binaryCesaroMean_one_tendsto :
    Tendsto (fun N => binaryCesaroMean 1 N) atTop (nhds 0) := by
  refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (binaryCesaroMean_one_of_pos hN).symm

/-- The ordinary binary upper frequency of `1` is zero. -/
theorem binaryCesaroMean_one_limsup :
    limsup (fun N => binaryCesaroMean 1 N) atTop = 0 :=
  binaryCesaroMean_one_tendsto.limsup_eq

/-- The ordinary binary word of `1` satisfies the low-frequency predicate. -/
theorem binary_one_low_frequency : HasBinaryFrequencyLimSupBelow 1 thetaCrit := by
  rw [HasBinaryFrequencyLimSupBelow, binaryCesaroMean_one_limsup]
  exact thetaCrit_pos

/-- Ordinary binary low frequency does not definitionally or logically yield
accelerated-orbit low frequency for arbitrary deterministic dynamics. -/
theorem binary_low_does_not_give_accelerated_low :
    HasBinaryFrequencyLimSupBelow 1 thetaCrit ∧
      ¬ HasOddFrequencyLimSupBelowOn skipTwoDynamics 1 thetaCrit :=
  ⟨binary_one_low_frequency, skipTwoDynamics_not_low_frequency_one⟩


end CollatzFrontierReduction

namespace CollatzFrontierCountermodels

/-!
# Level 5 frontier semantics: countermodels and exact distinctions

This autonomous component proves three negative statements needed by the
frontier-reduction interface.

* The raw sequence `1, 0, 1, 0, ...` has `liminf = 0` and `limsup = 1`.
  Thus low `liminf` does not imply low `limsup`.
* The Cesàro means of that sequence nevertheless tend to `1/2`.  The same
  periodic-average calculation applies to successor parity.  Successor
  dynamics therefore satisfies low upper accelerated-parity frequency while
  admitting no finite descent.  Cycle exclusion also holds vacuously.
* On the actual accelerated Collatz orbit of `1`, accelerated parity has
  Cesàro limit `1/2`, whereas the ordinary binary digits of the natural `1`
  have Cesàro limit `0`.  These observables cannot be interchanged.

No open Collatz assertion is assumed or proved here.
-/


open Filter Function Finset
open scoped Topology BigOperators

/-- The raw alternating sequence `1, 0, 1, 0, ...`. -/
noncomputable def alternating (n : ℕ) : ℝ := if n % 2 = 0 then 1 else 0

lemma alternating_nonneg (n : ℕ) : 0 ≤ alternating n := by
  unfold alternating
  split_ifs <;> norm_num

lemma alternating_le_one (n : ℕ) : alternating n ≤ 1 := by
  unfold alternating
  split_ifs <;> norm_num

lemma frequently_alternating_eq_one : ∃ᶠ n in atTop, alternating n = 1 := by
  rw [frequently_atTop]
  intro a
  refine ⟨2 * a, by omega, ?_⟩
  simp [alternating, Nat.mul_mod_right]

lemma frequently_alternating_eq_zero : ∃ᶠ n in atTop, alternating n = 0 := by
  rw [frequently_atTop]
  intro a
  refine ⟨2 * a + 1, by omega, ?_⟩
  simp [alternating, Nat.add_mod, Nat.mul_mod_right]

/-- The lower limit of the raw alternating sequence is exactly zero. -/
theorem liminf_alternating : liminf alternating atTop = 0 := by
  apply le_antisymm
  · apply liminf_le_of_frequently_le _
      (isBoundedUnder_of ⟨0, alternating_nonneg⟩)
    exact frequently_alternating_eq_zero.mono fun n hn => hn.le
  · exact le_liminf_of_le
      (isCoboundedUnder_ge_of_le atTop alternating_le_one)
      (Eventually.of_forall alternating_nonneg)

/-- The upper limit of the raw alternating sequence is exactly one. -/
theorem limsup_alternating : limsup alternating atTop = 1 := by
  apply le_antisymm
  · exact limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop alternating_nonneg)
      (Eventually.of_forall alternating_le_one)
  · apply le_limsup_of_frequently_le _
      (isBoundedUnder_of ⟨1, alternating_le_one⟩)
    exact frequently_alternating_eq_one.mono fun n hn => hn.ge

/-- The critical logarithmic frequency threshold used in the frontier files. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

theorem thetaCrit_pos : 0 < thetaCrit := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem thetaCrit_lt_one : thetaCrit < 1 := by
  rw [thetaCrit, div_lt_one (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- A raw sequence has low `liminf` at `thetaCrit`, but not low `limsup`.
No `liminf`-to-`limsup` reduction is therefore valid. -/
theorem low_liminf_does_not_imply_low_limsup :
    liminf alternating atTop < thetaCrit ∧
      ¬ limsup alternating atTop < thetaCrit := by
  rw [liminf_alternating, limsup_alternating]
  exact ⟨thetaCrit_pos, not_lt_of_ge thetaCrit_lt_one.le⟩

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

/-- A nonnegative periodic sequence has Cesàro limit equal to its average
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

/-- The alternating sequence has period two. -/
theorem alternating_periodic : Periodic alternating 2 := by
  intro k
  unfold alternating
  have hmod : (k + 2) % 2 = k % 2 := by omega
  rw [hmod]

/-- Its sum over one period is one. -/
theorem alternating_sum_two : (∑ k ∈ range 2, alternating k) = 1 := by
  rw [show range 2 = {0, 1} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [alternating]

/-- The raw alternating sequence does not converge, but its Cesàro means do. -/
theorem alternating_tendsto_prefixAverage :
    Tendsto (prefixAverage alternating) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := tendsto_prefixAverage_of_periodic
    (f := alternating) (m := 2) (by omega)
    alternating_periodic alternating_nonneg
  rw [alternating_sum_two] at h
  norm_num at h
  exact h

/-- A natural-valued deterministic parity observable, as a real sequence. -/
noncomputable def orbitOddReal (T : ℕ → ℕ) (n : ℕ) (k : ℕ) : ℝ :=
  if (T^[k] n) % 2 = 1 then 1 else 0

/-- Low upper Cesàro frequency for the parity of a deterministic orbit. -/
def HasOddFrequencyLimSupBelow (T : ℕ → ℕ) (n : ℕ) (θ : ℝ) : Prop :=
  limsup (prefixAverage (orbitOddReal T n)) atTop < θ

/-- Actual finite descent; time zero is allowed but can never witness it. -/
def HasFiniteDescent (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n < n

/-- Every positive periodic point is one of the two permitted trivial points. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, (0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x) → x = 1 ∨ x = 2

/-- The successor countermodel. -/
def successorDynamics (n : ℕ) : ℕ := n + 1

@[simp] theorem iterate_successorDynamics (n k : ℕ) :
    successorDynamics^[k] n = n + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl

/-- Successor parity is periodic with period two. -/
theorem successorOdd_periodic (n : ℕ) :
    Periodic (orbitOddReal successorDynamics n) 2 := by
  intro k
  unfold orbitOddReal
  rw [iterate_successorDynamics, iterate_successorDynamics]
  have hmod : (n + (k + 2)) % 2 = (n + k) % 2 := by omega
  rw [hmod]

/-- One of the first two successor-parity values is odd. -/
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

/-- Every successor orbit has parity Cesàro limit `1/2`. -/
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

theorem successorOdd_limsup (n : ℕ) :
    limsup (prefixAverage (orbitOddReal successorDynamics n)) atTop = 1 / 2 :=
  (successorOdd_tendsto n).limsup_eq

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

/-- Every successor orbit satisfies the low-`limsup` threshold. -/
theorem successorDynamics_low_frequency (n : ℕ) :
    HasOddFrequencyLimSupBelow successorDynamics n thetaCrit := by
  rw [HasOddFrequencyLimSupBelow, successorOdd_limsup]
  exact half_lt_thetaCrit

/-- No successor orbit ever descends below its initial value. -/
theorem successorDynamics_no_descent (n : ℕ) :
    ¬ HasFiniteDescent successorDynamics n := by
  rintro ⟨k, hk⟩
  rw [iterate_successorDynamics] at hk
  omega

/-- Successor dynamics has no positive periodic points. -/
theorem successorDynamics_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles successorDynamics := by
  intro x hx
  obtain ⟨p, hp, hperiod⟩ := hx.2
  rw [iterate_successorDynamics] at hperiod
  omega

/-- Low upper parity frequency and full positive-cycle exclusion together do
not imply finite descent.  Lyapunov descent remains a separate input. -/
theorem low_frequency_and_cycle_exclusion_do_not_imply_descent :
    HasOddFrequencyLimSupBelow successorDynamics 2 thetaCrit ∧
      OnlyTrivialPositiveCycles successorDynamics ∧
      ¬ HasFiniteDescent successorDynamics 2 := by
  exact ⟨successorDynamics_low_frequency 2,
    successorDynamics_onlyTrivialPositiveCycles, successorDynamics_no_descent 2⟩

/-- The accelerated Collatz map, used only for the semantic comparison below. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Its orbit, with time zero equal to the input. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

lemma acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- The accelerated orbit of `1` alternates exactly between `1` and `2`. -/
theorem acceleratedOrbit_one (k : ℕ) :
    acceleratedOrbit 1 k = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [acceleratedOrbit_succ, ih]
      by_cases hk : k % 2 = 0
      · have hk' : (k + 1) % 2 = 1 := by omega
        simp [hk, hk']
      · have hk0 : k % 2 = 1 := by omega
        have hk' : (k + 1) % 2 = 0 := by omega
        simp [hk0, hk']

/-- The actual accelerated parity stream of `1` is the raw alternating stream. -/
theorem accelerated_one_orbitOddReal :
    orbitOddReal acceleratedStep 1 = alternating := by
  funext k
  unfold orbitOddReal alternating
  change (if (acceleratedOrbit 1 k) % 2 = 1 then (1 : ℝ) else 0) = _
  rw [acceleratedOrbit_one]
  by_cases hk : k % 2 = 0 <;> simp [hk]

/-- Accelerated parity on the trivial natural cycle has frequency `1/2`. -/
theorem accelerated_one_parity_tendsto :
    Tendsto (prefixAverage (orbitOddReal acceleratedStep 1)) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  rw [accelerated_one_orbitOddReal]
  exact alternating_tendsto_prefixAverage

/-- The ordinary base-two digits of a natural, as a real sequence. -/
noncomputable def binaryReal (n : ℕ) (k : ℕ) : ℝ :=
  if n.testBit k = true then 1 else 0

/-- The only nonzero ordinary binary digit of `1` occurs at index zero. -/
theorem binaryReal_one (k : ℕ) : binaryReal 1 k = if k = 0 then 1 else 0 := by
  unfold binaryReal
  cases k with
  | zero => norm_num [Nat.testBit]
  | succ k =>
      have hlt : 1 < 2 ^ (k + 1) :=
        Nat.one_lt_pow (by omega) (by norm_num)
      simp [Nat.testBit_eq_false_of_lt hlt]

/-- The binary-prefix sum of `1` is zero at time zero and one thereafter. -/
theorem sum_binaryReal_one (N : ℕ) :
    (∑ k ∈ range N, binaryReal 1 k) = if N = 0 then 0 else 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_range_succ, ih, binaryReal_one]
      by_cases hN : N = 0
      · subst N
        norm_num
      · simp [hN]

/-- The ordinary binary digits of `1` have Cesàro limit zero. -/
theorem binary_one_tendsto_prefixAverage :
    Tendsto (prefixAverage (binaryReal 1)) atTop (𝓝 0) := by
  apply tendsto_one_div_atTop_nhds_zero_nat.congr'
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [prefixAverage, sum_binaryReal_one]
  simp [hN]

/-- On the same natural `1`, accelerated-orbit parity frequency is `1/2`,
while ordinary binary-digit frequency is `0`. -/
theorem accelerated_parity_frequency_ne_binary_frequency :
    limsup (prefixAverage (orbitOddReal acceleratedStep 1)) atTop = 1 / 2 ∧
      limsup (prefixAverage (binaryReal 1)) atTop = 0 ∧
      (1 / 2 : ℝ) ≠ 0 := by
  exact ⟨accelerated_one_parity_tendsto.limsup_eq,
    binary_one_tendsto_prefixAverage.limsup_eq, by norm_num⟩

end CollatzFrontierCountermodels

namespace CollatzFrontierAudit

/-!
# Independent audit of Level 5 frontier statements

This file contains only elementary proved facts and countermodels.  It does not
assert finite-prefix rigidity, Lyapunov descent, cycle exclusion, boundedness,
or the Collatz conjecture for the actual accelerated Collatz map.

The countermodel in the last section uses the actual ordinary-binary Cesàro
frequency on natural images.  That frequency is proved to tend to zero, while
positive-cycle exclusion holds vacuously for a strictly increasing dynamics.
It is not represented as a model of the actual Level 4 coherent 2-adic
hypothesis.  Its purpose is to show that these two kinds of information have
no generic projection to accelerated-orbit finite-prefix rigidity.
-/


open Filter Function
open scoped Topology BigOperators

/-- The accelerated map used in the boundary tests. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Time zero is the initial value. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-! ## Bit-length and binary-window boundaries -/

/-- The even formula includes zero, with truncated subtraction on naturals. -/
theorem size_step_zero : Nat.size (acceleratedStep 0) = Nat.size 0 - 1 := by
  decide

/-- `n = 1` is an equality overflow case: `3*n+1 = 2^(L+1)`. -/
theorem size_step_one_boundary :
    Nat.size 1 = 1 ∧ Nat.size (acceleratedStep 1) = 2 ∧
      3 * 1 + 1 = 2 ^ (1 + 1) := by
  decide

/-- At `n = 5`, overflow is detected by `≤`, not by strict `<`. -/
theorem overflow_threshold_must_be_nonstrict :
    Nat.size 5 = 3 ∧ Nat.size (acceleratedStep 5) = 4 ∧
      3 * 5 + 1 = 2 ^ (3 + 1) ∧ ¬ 2 ^ (3 + 1) < 3 * 5 + 1 := by
  decide

/-- Further requested exact tests: no overflow at `9`, overflow at `3`. -/
theorem requested_size_tests :
    Nat.size (acceleratedStep 3) = 3 ∧
      2 ^ (Nat.size 3 + 1) ≤ 3 * 3 + 1 ∧
      Nat.size (acceleratedStep 9) = Nat.size 9 ∧
      3 * 9 + 1 < 2 ^ (Nat.size 9 + 1) := by
  decide

/-- A power-of-two upper endpoint is not covered by `Nat.size n ≤ L`. -/
theorem size_power_two_not_le_exponent (L : ℕ) : ¬ Nat.size (2 ^ L) ≤ L := by
  rw [Nat.size_pow]
  omega

/-- The corresponding binary window cannot stop before index `L`. -/
theorem power_two_has_bit_at_exponent (L : ℕ) : (2 ^ L).testBit L = true :=
  Nat.testBit_two_pow_self

/-- Even at `n = 1`, the window `L-1 ≤ j` would wrongly erase the units bit. -/
theorem one_shows_L_sub_one_window_is_too_short :
    Nat.size 1 = 1 ∧ Nat.testBit 1 (1 - 1) = true := by
  decide

/-- No positive odd number has the zero bit-length. -/
theorem odd_size_ne_zero {n : ℕ} (hn : n % 2 = 1) : Nat.size n ≠ 0 := by
  intro hsize
  have hzero : n = 0 := Nat.size_eq_zero.mp hsize
  subst n
  norm_num at hn

/-- The zero binary support is empty, so the `L = 0` window is valid. -/
theorem zero_testBit_window (j : ℕ) : Nat.testBit 0 j = false := by
  simp

/-! ## The pigeonhole off-by-one boundary -/

/-- The successor map on `{0, ..., B}`, wrapping at the upper endpoint. -/
def cappedSucc (B n : ℕ) : ℕ := if n < B then n + 1 else 0

theorem cappedSucc_le {B n : ℕ} (hn : n ≤ B) : cappedSucc B n ≤ B := by
  unfold cappedSucc
  split_ifs <;> omega

theorem cappedSucc_iterate_le (B k : ℕ) : (cappedSucc B)^[k] 0 ≤ B := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact cappedSucc_le ih

/-- Before wrapping, the capped successor orbit is just the time index. -/
theorem cappedSucc_iterate_of_le {B k : ℕ} (hk : k ≤ B) :
    (cappedSucc B)^[k] 0 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k ≤ B := by omega
      rw [Function.iterate_succ_apply', ih hk']
      simp [cappedSucc, show k < B by omega]

/-- With the non-strict bound `orbit ≤ 2^L`, the first `2^L+1` values can all
be distinct.  Thus the strict bound `orbit < 2^L` is essential when only
`2^L+1` iterates are mapped into `Fin (2^L)`. -/
theorem weak_power_bound_has_no_forced_prefix_repeat (L : ℕ) :
    (∀ k : ℕ, (cappedSucc (2 ^ L))^[k] 0 ≤ 2 ^ L) ∧
      (∀ i j : ℕ, i < 2 ^ L + 1 → j < 2 ^ L + 1 →
        (cappedSucc (2 ^ L))^[i] 0 = (cappedSucc (2 ^ L))^[j] 0 → i = j) := by
  constructor
  · exact cappedSucc_iterate_le (2 ^ L)
  · intro i j hi hj heq
    have hi' : i ≤ 2 ^ L := by omega
    have hj' : j ≤ 2 ^ L := by omega
    rw [cappedSucc_iterate_of_le hi', cappedSucc_iterate_of_le hj'] at heq
    exact heq

/-! ## Zero must be excluded from strong cycle quantifiers -/

/-- Zero is a positive-period point of the actual accelerated map. -/
theorem accelerated_zero_has_positive_period :
    ∃ p : ℕ, 0 < p ∧ acceleratedStep^[p] 0 = 0 := by
  exact ⟨1, by norm_num, by decide⟩

/-- Cycle exclusion over all naturals, without a positivity restriction. -/
def AllPeriodicPointsTrivial (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, (∃ p : ℕ, 0 < p ∧ T^[p] x = x) → x = 1 ∨ x = 2

/-- The unrestricted cycle-exclusion strengthening is false at zero. -/
theorem all_natural_cycle_exclusion_is_false :
    ¬ AllPeriodicPointsTrivial acceleratedStep := by
  intro h
  rcases h 0 accelerated_zero_has_positive_period with h0 | h0 <;> norm_num at h0

/-! ## Affine membership alone supplies no height rank -/

/-- Membership in the scalar affine cycle equation `Λ*n = C`. -/
def AffineMembership (k S C n : ℕ) : Prop :=
  ((2 : ℤ) ^ k - 3 ^ S) * (n : ℤ) = (C : ℤ)

/-- Positive scalar affine data, including both positivity side conditions. -/
def PositiveAffineMembership (k S C n : ℕ) : Prop :=
  0 < n ∧ 0 < S ∧ 0 < (2 : ℤ) ^ k - 3 ^ S ∧ AffineMembership k S C n

/-- For fixed `k = 2`, `S = 1`, every natural height occurs when the correction
is unconstrained: take `Λ = 1` and `C = n`.  This is a countermodel to deriving
a rank from scalar affine/divisibility data alone, not an actual Collatz cycle.
-/
theorem affine_membership_has_arbitrary_height (L : ℕ) :
    ∃ n C : ℕ, PositiveAffineMembership 2 1 C n ∧ 2 ^ L ≤ n := by
  refine ⟨2 ^ L, 2 ^ L, ⟨by positivity, by norm_num, by norm_num, ?_⟩, le_rfl⟩
  norm_num [AffineMembership]

/-- Consequently there is no bound `n < 2^L` depending only on `(k,S)` for
unconstrained positive scalar affine membership. -/
theorem no_uniform_rank_from_affine_membership :
    ¬ ∃ L : ℕ, ∀ n C : ℕ, PositiveAffineMembership 2 1 C n → n < 2 ^ L := by
  rintro ⟨L, hL⟩
  obtain ⟨n, C, hmem, hn⟩ := affine_membership_has_arbitrary_height L
  exact (not_lt_of_ge hn) (hL n C hmem)

/-! ## Legacy binary carry does not generically supply accelerated rigidity -/

/-- Positive-cycle exclusion for a deterministic natural map. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, (0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x) → x = 1 ∨ x = 2

/-- The two informational components in a legacy-carry-shaped hypothesis.
`binaryHigh` is an ordinary-binary predicate, not accelerated parity. -/
def LegacyCarryShape (binaryHigh : ℕ → Prop) (T : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 0 < n → ¬ binaryHigh n) ∧ OnlyTrivialPositiveCycles T

/-- Number of odd accelerated-orbit values in the first `N` places. -/
def oddCount (T : ℕ → ℕ) (n N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if (T^[k] n) % 2 = 1 then 1 else 0

/-- The finite accelerated-parity Cesàro mean. -/
noncomputable def cesaroMean (T : ℕ → ℕ) (n N : ℕ) : ℝ :=
  (oddCount T n N : ℝ) / (N : ℝ)

/-- The critical logarithmic threshold. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

theorem thetaCrit_pos : 0 < thetaCrit := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- Ordinary binary streams, distinct from accelerated-orbit parity. -/
abbrev BinaryProgram := ℕ → Bool

def binaryProgram (n : ℕ) : BinaryProgram := fun k => n.testBit k

def BinaryFinitary (ω : BinaryProgram) : Prop :=
  ∃ L : ℕ, ∀ k : ℕ, L ≤ k → ω k = false

def binaryTrueCount (ω : BinaryProgram) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if ω k = true then 1 else 0

noncomputable def binaryFrequency (ω : BinaryProgram) (N : ℕ) : ℝ :=
  (binaryTrueCount ω N : ℝ) / (N : ℝ)

/-- The legacy high-tail predicate on a natural ordinary-binary image. -/
def HighBinaryFrequency (n : ℕ) : Prop :=
  thetaCrit ≤ liminf (binaryFrequency (binaryProgram n)) atTop

theorem binaryProgram_finitary (n : ℕ) : BinaryFinitary (binaryProgram n) := by
  refine ⟨Nat.size n, fun k hk => ?_⟩
  apply Nat.testBit_eq_false_of_lt
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by omega) hk)

theorem binaryTrueCount_eq_of_tail_false {ω : BinaryProgram} {L M : ℕ}
    (hLM : L ≤ M) (hbound : ∀ k : ℕ, L ≤ k → ω k = false) :
    binaryTrueCount ω M = binaryTrueCount ω L := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hLM)
  intro k _hkM hkL
  have hLk : L ≤ k := Nat.le_of_not_gt (by simpa using hkL)
  rw [hbound k hLk]
  simp

theorem binaryTrueCount_eventually_constant {ω : BinaryProgram}
    (hω : BinaryFinitary ω) :
    ∃ C : ℕ, (fun M : ℕ => binaryTrueCount ω M) =ᶠ[atTop] fun _ => C := by
  obtain ⟨L, hL⟩ := hω
  refine ⟨binaryTrueCount ω L, ?_⟩
  filter_upwards [eventually_ge_atTop L] with M hM
  exact binaryTrueCount_eq_of_tail_false hM hL

theorem binaryFrequency_eventually_eq {ω : BinaryProgram} (hω : BinaryFinitary ω) :
    ∃ C : ℝ, (fun N : ℕ => C / (N : ℝ)) =ᶠ[atTop] binaryFrequency ω := by
  obtain ⟨C, hC⟩ := binaryTrueCount_eventually_constant hω
  refine ⟨(C : ℝ), ?_⟩
  filter_upwards [hC] with M hM
  rw [binaryFrequency, hM]

/-- Every finitary ordinary-binary frequency tends to zero. -/
theorem tendsto_binaryFrequency_of_finitary {ω : BinaryProgram}
    (hω : BinaryFinitary ω) : Tendsto (binaryFrequency ω) atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := binaryFrequency_eventually_eq hω
  exact (tendsto_const_div_atTop_nhds_zero_nat C).congr' hC

/-- In particular every natural image has zero ordinary-binary liminf and is
not high-frequency at the strictly positive critical threshold. -/
theorem not_highBinaryFrequency (n : ℕ) : ¬ HighBinaryFrequency n := by
  rw [HighBinaryFrequency, (tendsto_binaryFrequency_of_finitary
    (binaryProgram_finitary n)).liminf_eq]
  exact not_le_of_gt thetaCrit_pos

/-- Natural-image form of the legacy carry information for a dynamics `T`. -/
def LegacyNaturalCarry (T : ℕ → ℕ) : Prop :=
  LegacyCarryShape HighBinaryFrequency T

/-- The Level 3/4 low upper-frequency predicate. -/
def HasOddFrequencyLimSupBelow (T : ℕ → ℕ) (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean T n N) atTop < θ

/-- Finite-prefix rigidity for a deterministic map. -/
def AcceleratedRigidity (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow T n thetaCrit

/-- A strictly increasing map all of whose positive iterates preserve oddness. -/
def oddStep (n : ℕ) : ℕ := 2 * n + 1

theorem le_iterate_of_lt_step {T : ℕ → ℕ} (hT : ∀ n, n < T n) (n k : ℕ) :
    n + k ≤ T^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hnext := hT (T^[k] n)
      omega

theorem no_positive_period_of_lt_step {T : ℕ → ℕ} (hT : ∀ n, n < T n)
    {n p : ℕ} (hp : 0 < p) (hper : T^[p] n = n) : False := by
  have hle := le_iterate_of_lt_step hT n p
  rw [hper] at hle
  omega

/-- The countermodel has no positive periodic point at all. -/
theorem oddStep_onlyTrivialPositiveCycles : OnlyTrivialPositiveCycles oddStep := by
  intro x hx
  obtain ⟨_hxpos, p, hp, hper⟩ := hx
  exact (no_positive_period_of_lt_step (fun n => by unfold oddStep; omega) hp hper).elim

/-- Actual natural-image legacy binary information and cycle exclusion both
hold for this model.  The first conjunct is the proved zero-frequency fact;
the second is vacuous because the dynamics is strictly increasing. -/
theorem oddStep_legacyNaturalCarry : LegacyNaturalCarry oddStep := by
  exact ⟨fun n _ => not_highBinaryFrequency n, oddStep_onlyTrivialPositiveCycles⟩

theorem oddStep_preserves_odd {n : ℕ} (hn : n % 2 = 1) : oddStep n % 2 = 1 := by
  unfold oddStep
  omega

theorem oddStep_iterate_odd {n : ℕ} (hn : n % 2 = 1) (k : ℕ) :
    (oddStep^[k] n) % 2 = 1 := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact oddStep_preserves_odd ih

theorem oddStep_oddCount {n : ℕ} (hn : n % 2 = 1) (N : ℕ) :
    oddCount oddStep n N = N := by
  unfold oddCount
  simp [oddStep_iterate_odd hn]

theorem oddStep_cesaroMean {n N : ℕ} (hn : n % 2 = 1) (hN : 0 < N) :
    cesaroMean oddStep n N = 1 := by
  unfold cesaroMean
  rw [oddStep_oddCount hn]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  exact div_self hN0

theorem oddStep_cesaroMean_tendsto {n : ℕ} (hn : n % 2 = 1) :
    Tendsto (fun N => cesaroMean oddStep n N) atTop (nhds 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (oddStep_cesaroMean hn hN).symm

/-- Every initially odd `oddStep` orbit has upper odd frequency exactly one. -/
theorem oddStep_limsup {n : ℕ} (hn : n % 2 = 1) :
    limsup (fun N => cesaroMean oddStep n N) atTop = 1 :=
  (oddStep_cesaroMean_tendsto hn).limsup_eq

theorem thetaCrit_lt_one : thetaCrit < 1 := by
  rw [thetaCrit, div_lt_one (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Hence this legacy-carry-shaped model does not satisfy accelerated rigidity. -/
theorem oddStep_not_acceleratedRigidity : ¬ AcceleratedRigidity oddStep := by
  intro hR
  have h := hR 3 (by norm_num)
  rw [HasOddFrequencyLimSupBelow, oddStep_limsup (by norm_num : 3 % 2 = 1)] at h
  linarith [thetaCrit_lt_one]

/-- The exact non-reduction on natural binary images: zero ordinary-binary
frequency and vacuous positive-cycle exclusion coexist with upper accelerated
frequency one, hence without finite-prefix rigidity. -/
theorem legacy_natural_carry_does_not_imply_accelerated_rigidity :
    LegacyNaturalCarry oddStep ∧ ¬ AcceleratedRigidity oddStep :=
  ⟨oddStep_legacyNaturalCarry, oddStep_not_acceleratedRigidity⟩

/-- Corrected interface: accelerated rigidity must be inserted explicitly into
a refined carry package; it is not recovered from the legacy conjuncts. -/
def RefinedNaturalCarry (T : ℕ → ℕ) : Prop :=
  LegacyNaturalCarry T ∧ AcceleratedRigidity T

theorem rigidity_of_refinedNaturalCarry {T : ℕ → ℕ}
    (h : RefinedNaturalCarry T) : AcceleratedRigidity T := h.2
end CollatzFrontierAudit

namespace CollatzFrontierReduction

/-- Binary length used throughout the frontier architecture. -/
abbrev bitLength (n : ℕ) : ℕ := Nat.size n

/- The common accelerated map and orbit are defined in the Level 6 component
and are definitionally equal to every other component copy. -/

/-- Ordinary boundedness of one orbit. -/
abbrev OrbitBounded (n : ℕ) : Prop := CollatzLevel5Bounded.OrbitBounded n

/-- Uniform strict power-of-two bound. -/
abbrev PowerBounded (n : ℕ) : Prop := CollatzLevel5Bounded.PowerBounded n

/-- Uniform bound on the binary length. -/
abbrev SizeBounded (n : ℕ) : Prop := CollatzLevel5Bounded.SizeBounded n

/-- Uniform finite support of the ordinary binary expansion. -/
abbrev FiniteBitSupport (n : ℕ) : Prop := CollatzLevel5Bounded.FiniteBitSupport n

/-- The component definitions of the accelerated map agree definitionally. -/
theorem acceleratedStep_eq_bitLength_component (n : ℕ) :
    acceleratedStep n = CollatzLevel5BitLength.acceleratedStep n := rfl

/-- [P] Exact even-step bit-length decrease. -/
theorem bitLength_acceleratedStep_of_even {n : ℕ} (hn : n % 2 = 0) :
    bitLength (acceleratedStep n) = bitLength n - 1 :=
  CollatzLevel5BitLength.size_acceleratedStep_of_even hn

/-- [P] An odd step has only the outcomes `L` and `L + 1`. -/
theorem bitLength_acceleratedStep_eq_or_eq_add_one_of_odd_pos {n : ℕ}
    (hn : 0 < n) (hodd : n % 2 = 1) :
    bitLength (acceleratedStep n) = bitLength n ∨
      bitLength (acceleratedStep n) = bitLength n + 1 :=
  CollatzLevel5BitLength.size_acceleratedStep_eq_or_eq_add_one_of_odd_pos hn hodd

/-- [P] Exact overflow condition for the odd step. -/
theorem bitLength_acceleratedStep_eq_add_one_iff_of_odd_pos {n : ℕ}
    (hn : 0 < n) (hodd : n % 2 = 1) :
    bitLength (acceleratedStep n) = bitLength n + 1 ↔
      2 ^ (bitLength n + 1) ≤ 3 * n + 1 :=
  CollatzLevel5BitLength.size_acceleratedStep_eq_add_one_iff_of_odd_pos hn hodd

/-- [P] Exact non-overflow condition for the odd step. -/
theorem bitLength_acceleratedStep_eq_iff_of_odd_pos {n : ℕ}
    (hn : 0 < n) (hodd : n % 2 = 1) :
    bitLength (acceleratedStep n) = bitLength n ↔
      3 * n + 1 < 2 ^ (bitLength n + 1) :=
  CollatzLevel5BitLength.size_acceleratedStep_eq_iff_of_odd_pos hn hodd

/-- [P] The four bounded-orbit interfaces are equivalent. -/
theorem orbitBounded_iff_powerBounded (n : ℕ) :
    OrbitBounded n ↔ PowerBounded n :=
  CollatzLevel5Bounded.orbitBounded_iff_powerBounded n

theorem orbitBounded_iff_sizeBounded (n : ℕ) :
    OrbitBounded n ↔ SizeBounded n :=
  CollatzLevel5Bounded.orbitBounded_iff_sizeBounded n

theorem orbitBounded_iff_finiteBitSupport (n : ℕ) :
    OrbitBounded n ↔ FiniteBitSupport n :=
  CollatzLevel5Bounded.orbitBounded_iff_finiteBitSupport n

/-- [P] A power bound gives a positive-period point before time `2^L`. -/
theorem exists_positive_period_of_powerBounded {n L : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ L) :
    ∃ i p : ℕ, 0 < p ∧ i + p ≤ 2 ^ L ∧
      acceleratedOrbit (acceleratedOrbit n i) p = acceleratedOrbit n i :=
  CollatzLevel5Bounded.exists_positive_period_of_powerBounded h

/-- [P] Packaged constructive finitary pigeonhole. -/
theorem exists_positive_period_of_orbitBounded {n : ℕ} (hn : OrbitBounded n) :
    ∃ L i p : ℕ, 0 < p ∧ i + p ≤ 2 ^ L ∧
      acceleratedOrbit (acceleratedOrbit n i) p = acceleratedOrbit n i :=
  CollatzLevel5Bounded.exists_positive_period_of_orbitBounded hn

/-- Coherent 2-adic integers, reused for the Level 4 stabilization interface. -/
abbrev Coherent2AdicInt := CollatzLevel5Coherent.Coherent2AdicInt

/-- Diagonal natural image in the coherent inverse limit. -/
abbrev natTo2Adic (n : ℕ) : Coherent2AdicInt := CollatzLevel5Coherent.natTo2Adic n

/-- Level-4 stabilization of least nonnegative representatives. -/
abbrev StabilizesFrom (z : Coherent2AdicInt) (L : ℕ) : Prop :=
  CollatzLevel5Coherent.StabilizesFrom z L

/-- Uniform coherent stabilization along an orbit. -/
abbrev OrbitHighBitStabilization (n : ℕ) : Prop :=
  CollatzLevel5Coherent.OrbitHighBitStabilization n

/-- [P] Diagonal stabilization from `L` is exactly the bound `x < 2^L`. -/
theorem stabilizesFrom_natTo2Adic_iff_lt_twoPow (x L : ℕ) :
    StabilizesFrom (natTo2Adic x) L ↔ x < 2 ^ L :=
  CollatzLevel5Coherent.stabilizesFrom_natTo2Adic_iff_lt_twoPow x L

/-- [P] Boundedness is exactly uniform coherent high-bit stabilization. -/
theorem orbitBounded_iff_orbitHighBitStabilization (n : ℕ) :
    OrbitBounded n ↔ OrbitHighBitStabilization n :=
  CollatzLevel5Coherent.orbitBounded_iff_orbitHighBitStabilization n

/-- [P] Every diagonal natural is finitary; no uniform effective rank follows
from stabilization alone. -/
theorem isFinitaryProgram_natTo2Adic (x : ℕ) :
    CollatzLevel5Coherent.IsFinitaryProgram (natTo2Adic x) :=
  CollatzLevel5Coherent.isFinitaryProgram_natTo2Adic x

/-- The bounded-orbit notion agrees with the generic Level 6 interface. -/
theorem orbitBounded_iff_boundedOrbit (n : ℕ) :
    OrbitBounded n ↔ BoundedOrbit acceleratedStep n := Iff.rfl

/-- [H] Periodic part of the finitary carry obstruction. -/
abbrev PeriodicFinitaryObstruction (T : ℕ → ℕ) : Prop :=
  CollatzLevel5Periodic.FinitaryNaturalCycleExclusion T

/-- [P] Periodic finitary obstruction is exactly positive cycle exclusion. -/
theorem periodicFinitaryObstruction_iff_onlyTrivialPositiveCycles (T : ℕ → ℕ) :
    PeriodicFinitaryObstruction T ↔ OnlyTrivialPositiveCycles T :=
  CollatzLevel5Periodic.finitaryNaturalCycleExclusion_iff_onlyTrivialPositiveCycles T

/-- [H] Aperiodic high-tail obstruction in the accelerated `limsup` sense.
This is an explicit new interface, not the old ordinary-binary carry fact. -/
abbrev AperiodicHighTailObstruction : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

/-- [P] Exact decomposition into periodic and aperiodic frontier inputs. -/
theorem refinedCarry_iff_periodic_and_aperiodic :
    RefinedFinitaryCarryObstruction ↔
      PeriodicFinitaryObstruction acceleratedStep ∧ AperiodicHighTailObstruction := by
  constructor
  · intro h
    exact ⟨(periodicFinitaryObstruction_iff_onlyTrivialPositiveCycles
      acceleratedStep).mpr h.onlyTrivialCycles, h.below_threshold⟩
  · rintro ⟨hp, ha⟩
    exact { below_threshold := ha, onlyTrivialCycles :=
      (periodicFinitaryObstruction_iff_onlyTrivialPositiveCycles acceleratedStep).mp hp }

/-- [H] The penultimate package: Baker/cycle exclusion, finite-prefix rigidity
and the separate carry-to-descent Lyapunov bridge. Every field remains open. -/
abbrev Level6_PenultimateCarryAndBakerBridge : Prop := Level6

/-- The final positive Collatz statement. It is not asserted without Level 6. -/
abbrev Level7_CompleteCollatzConjecture : Prop := Level7

end CollatzFrontierReduction

/-!
# Level 6: continued fractions, exact cycle bounds and carry balance

This autonomous module distinguishes proved arithmetic [P], conditional
closures [C], and open interfaces [H]. It makes no unconditional Collatz
claim. Correction factors and subcritical cases remain explicit.
-/



namespace CollatzDiophantineRigidity
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- The number of odd steps before time `k`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

/-- The exact additive correction, initially in the integers.  At an odd step
at time `k`, the new summand is `2^k`, not `2^(k-1)` or `2^(k+1)`. -/
def cycleCorrectionZ (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      if acceleratedOrbit n k % 2 = 0 then cycleCorrectionZ n k
      else 3 * cycleCorrectionZ n k + 2 ^ k

@[simp] theorem cycleCorrectionZ_zero (n : ℕ) : cycleCorrectionZ n 0 = 0 := rfl

theorem cycleCorrectionZ_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleCorrectionZ n (k + 1) = cycleCorrectionZ n k := by
  simp [cycleCorrectionZ, h]

theorem cycleCorrectionZ_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleCorrectionZ n (k + 1) = 3 * cycleCorrectionZ n k + 2 ^ k := by
  simp [cycleCorrectionZ, h]

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

theorem cycleOdds_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  simp [cycleOdds, h]

theorem cycleOdds_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]

/-- The fundamental exact identity in `ℤ`. -/
theorem two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ (n : ℕ) :
    ∀ k : ℕ, (2 : ℤ) ^ k * (acceleratedOrbit n k : ℤ) =
      3 ^ (cycleOdds n k) * (n : ℤ) + cycleCorrectionZ n k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · have hdivZ : (2 : ℤ) ∣ (acceleratedOrbit n k : ℤ) := by
          apply Int.dvd_of_emod_eq_zero
          exact_mod_cast h
        have hstepZ : (acceleratedStep (acceleratedOrbit n k) : ℤ) =
            (acceleratedOrbit n k : ℤ) / 2 := by
          simp only [acceleratedStep, h, ↓reduceIte]
          exact Int.natCast_div _ _
        have htwo : 2 * ((acceleratedOrbit n k : ℤ) / 2) =
            (acceleratedOrbit n k : ℤ) := Int.mul_ediv_cancel' hdivZ
        rw [acceleratedOrbit_succ, hstepZ, cycleOdds_succ_of_even h,
          cycleCorrectionZ_succ_of_even h]
        calc
          (2 : ℤ) ^ (k + 1) * ((acceleratedOrbit n k : ℤ) / 2) =
              2 ^ k * (2 * ((acceleratedOrbit n k : ℤ) / 2)) := by ring
          _ = 2 ^ k * (acceleratedOrbit n k : ℤ) := by rw [htwo]
          _ = 3 ^ cycleOdds n k * (n : ℤ) + cycleCorrectionZ n k := ih
      · have hdiv : 2 ∣ 3 * acceleratedOrbit n k + 1 := by omega
        have hdivZ : (2 : ℤ) ∣ 3 * (acceleratedOrbit n k : ℤ) + 1 := by
          exact_mod_cast hdiv
        have hstepZ : (acceleratedStep (acceleratedOrbit n k) : ℤ) =
            (3 * (acceleratedOrbit n k : ℤ) + 1) / 2 := by
          simp only [acceleratedStep, h, ↓reduceIte]
          rw [Int.natCast_div]
          norm_cast
        have htwo : 2 * ((3 * (acceleratedOrbit n k : ℤ) + 1) / 2) =
            3 * (acceleratedOrbit n k : ℤ) + 1 := Int.mul_ediv_cancel' hdivZ
        rw [acceleratedOrbit_succ, hstepZ, cycleOdds_succ_of_odd h,
          cycleCorrectionZ_succ_of_odd h]
        calc
          (2 : ℤ) ^ (k + 1) * ((3 * (acceleratedOrbit n k : ℤ) + 1) / 2) =
              2 ^ k * (2 * ((3 * (acceleratedOrbit n k : ℤ) + 1) / 2)) := by ring
          _ = 2 ^ k * (3 * (acceleratedOrbit n k : ℤ) + 1) := by rw [htwo]
          _ = 3 * (2 ^ k * (acceleratedOrbit n k : ℤ)) + 2 ^ k := by ring
          _ = 3 * (3 ^ cycleOdds n k * (n : ℤ) + cycleCorrectionZ n k) + 2 ^ k := by
            rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * (n : ℤ) +
              (3 * cycleCorrectionZ n k + 2 ^ k) := by ring

/-- The same correction as a natural number.  Its recursion is proved to
agree with the integer recursion by casting; no subtraction is involved. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if acceleratedOrbit n k % 2 = 0 then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleCorrection_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleCorrection n (k + 1) = cycleCorrection n k := by
  simp [cycleCorrection, h]

theorem cycleCorrection_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleCorrection n (k + 1) = 3 * cycleCorrection n k + 2 ^ k := by
  simp [cycleCorrection, h]

@[simp] theorem natCast_cycleCorrection (n : ℕ) (k : ℕ) :
    (cycleCorrection n k : ℤ) = cycleCorrectionZ n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · simp [cycleCorrection, cycleCorrectionZ, h, ih]
      · simp [cycleCorrection, cycleCorrectionZ, h, ih]

/-- The integer correction is nonnegative. -/
theorem cycleCorrectionZ_nonneg (n : ℕ) (k : ℕ) : 0 ≤ cycleCorrectionZ n k := by
  rw [← natCast_cycleCorrection]
  exact Int.natCast_nonneg _

/-- There are at most `k` odd steps among the first `k` steps. -/
theorem cycleOdds_le (n : ℕ) (k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h]
        exact ih.trans (Nat.le_succ k)
      · rw [cycleOdds_succ_of_odd h]
        exact Nat.succ_le_succ ih

/-- Positive inputs stay positive under the accelerated map. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h <;> omega

/-- Every iterate of a positive input is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- If a prefix has no odd steps, its correction vanishes. -/
theorem cycleCorrectionZ_eq_zero_of_cycleOdds_eq_zero {n k : ℕ}
    (hS : cycleOdds n k = 0) : cycleCorrectionZ n k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleCorrectionZ_succ_of_even h]
        apply ih
        simpa [cycleOdds_succ_of_even h] using hS
      · rw [cycleOdds_succ_of_odd h] at hS
        omega

/-- Nat form of the correction-vanishing lemma. -/
theorem cycleCorrection_eq_zero_of_cycleOdds_eq_zero {n k : ℕ}
    (hS : cycleOdds n k = 0) : cycleCorrection n k = 0 := by
  have h := cycleCorrectionZ_eq_zero_of_cycleOdds_eq_zero (n := n) hS
  rw [← natCast_cycleCorrection] at h
  exact_mod_cast h

/-- The additive cycle equation in `ℤ`. -/
theorem cycle_eq_addZ {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    (2 : ℤ) ^ k * (n : ℤ) =
      3 ^ (cycleOdds n k) * (n : ℤ) + cycleCorrectionZ n k := by
  simpa [hcycle] using two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ n k

/-- The difference equation is derived in `ℤ`, where subtraction is exact. -/
theorem cycle_eq_subZ {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    ((2 : ℤ) ^ k - 3 ^ (cycleOdds n k)) * (n : ℤ) = cycleCorrectionZ n k := by
  have h := cycle_eq_addZ hcycle
  linear_combination h

/-- The additive cycle equation in `ℕ`. -/
theorem cycle_eq_add {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    2 ^ k * n = 3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  have h := cycle_eq_addZ hcycle
  rw [← natCast_cycleCorrection] at h
  exact_mod_cast h

/-- Nat subtraction occurs only after the exact integer difference equation
has been proved.  Distributivity of truncated subtraction makes the resulting
identity unconditional. -/
theorem cycle_eq_sub {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    (2 ^ k - 3 ^ (cycleOdds n k)) * n = cycleCorrection n k := by
  have h := cycle_eq_add hcycle
  rw [Nat.sub_mul]
  omega

/-- The real additive cycle equation. -/
theorem cycle_eq_add_real {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    (2 : ℝ) ^ k * (n : ℝ) =
      3 ^ (cycleOdds n k) * (n : ℝ) + (cycleCorrection n k : ℝ) := by
  exact_mod_cast cycle_eq_add hcycle

/-- The real difference cycle equation. -/
theorem cycle_eq_sub_real {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    ((2 : ℝ) ^ k - 3 ^ (cycleOdds n k)) * (n : ℝ) =
      (cycleCorrection n k : ℝ) := by
  have h := cycle_eq_add_real hcycle
  linear_combination h

/-- A positive closed orbit has nonnegative exponential gap. -/
theorem three_pow_le_two_pow_of_cycle {n k : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) : 3 ^ cycleOdds n k ≤ 2 ^ k := by
  have hnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ k - 3 ^ cycleOdds n k := by
    by_contra! hneg
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
    have hprod : ((2 : ℤ) ^ k - 3 ^ cycleOdds n k) * (n : ℤ) < 0 :=
      mul_neg_of_neg_of_pos hneg hnZ
    rw [cycle_eq_subZ hcycle] at hprod
    exact (not_lt_of_ge (cycleCorrectionZ_nonneg n k)) hprod
  exact_mod_cast (sub_nonneg.mp hnonneg)

/-- For a positive closed orbit, positivity of the correction is equivalent
to strict positivity of the exponential gap. -/
theorem cycleCorrection_pos_iff_gap_pos {n k : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) :
    0 < cycleCorrection n k ↔ (3 : ℝ) ^ cycleOdds n k < (2 : ℝ) ^ k := by
  have hgap : (0 : ℝ) ≤ (2 : ℝ) ^ k - 3 ^ cycleOdds n k := by
    have h := three_pow_le_two_pow_of_cycle hn hcycle
    have hR : (3 : ℝ) ^ cycleOdds n k ≤ (2 : ℝ) ^ k := by exact_mod_cast h
    exact sub_nonneg.mpr hR
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have heq := cycle_eq_sub_real hcycle
  constructor
  · intro hc
    have hcR : (0 : ℝ) < cycleCorrection n k := by exact_mod_cast hc
    by_contra! hnot
    have hz : (2 : ℝ) ^ k - 3 ^ cycleOdds n k = 0 :=
      le_antisymm (sub_nonpos.mpr hnot) hgap
    rw [hz, zero_mul] at heq
    exact (ne_of_gt hcR) heq.symm
  · intro hpos
    have hprod : (0 : ℝ) < ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) * (n : ℝ) :=
      mul_pos (sub_pos.mpr hpos) hnR
    rw [heq] at hprod
    exact_mod_cast hprod

/-- On a positive closed orbit, the exponential ratio is exactly one plus
the normalized correction.  This version also covers the zero-gap case. -/
theorem cycle_exp_ratio {n k : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) :
    (2 : ℝ) ^ k / 3 ^ cycleOdds n k =
      1 + (cycleCorrection n k : ℝ) / ((n : ℝ) * 3 ^ cycleOdds n k) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have h3 : (3 : ℝ) ^ cycleOdds n k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h := cycle_eq_add_real hcycle
  field_simp
  nlinarith

/-- The logarithmic form of the exact cycle equation.  No small-gap or
positivity assumption on the correction is needed for this equality. -/
theorem cycle_log_gap {n k : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) :
    (k : ℝ) * Real.log 2 - (cycleOdds n k : ℝ) * Real.log 3 =
      Real.log (1 + (cycleCorrection n k : ℝ) /
        ((n : ℝ) * 3 ^ cycleOdds n k)) := by
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (3 : ℝ) ^ cycleOdds n k ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    (k : ℝ) * Real.log 2 - (cycleOdds n k : ℝ) * Real.log 3 =
        Real.log ((2 : ℝ) ^ k) - Real.log ((3 : ℝ) ^ cycleOdds n k) := by
      rw [Real.log_pow, Real.log_pow]
    _ = Real.log ((2 : ℝ) ^ k / 3 ^ cycleOdds n k) :=
      (Real.log_div h2 h3).symm
    _ = Real.log (1 + (cycleCorrection n k : ℝ) /
        ((n : ℝ) * 3 ^ cycleOdds n k)) := by rw [cycle_exp_ratio hn hcycle]

/-- A positive nontrivial closed orbit must contain an odd step. -/
theorem cycleOdds_pos_of_cycle {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) : 0 < cycleOdds n k := by
  by_contra! hS
  have hS0 : cycleOdds n k = 0 := by omega
  have hc := cycleCorrection_eq_zero_of_cycleOdds_eq_zero hS0
  have heq := cycle_eq_add hcycle
  rw [hS0, pow_zero, one_mul, hc, add_zero] at heq
  have hpow : 1 < 2 ^ k := by
    exact Nat.one_lt_pow (Nat.ne_of_gt hk) (by norm_num)
  have hlt : n < 2 ^ k * n := by
    simpa using Nat.mul_lt_mul_of_pos_right hpow hn
  omega

/-- Both hypotheses in `cycleOdds_pos_of_cycle` are necessary: time zero is
closed with no odd step for every starting value. -/
theorem zero_time_closed_and_cycleOdds_zero (n : ℕ) :
    acceleratedOrbit n 0 = n ∧ cycleOdds n 0 = 0 := ⟨rfl, rfl⟩

/-- The zero orbit is a closed no-odd-step orbit of every positive length. -/
theorem zero_orbit_closed_and_cycleOdds_zero (k : ℕ) :
    acceleratedOrbit 0 k = 0 ∧ cycleOdds 0 k = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      have hstep : acceleratedStep 0 = 0 := by norm_num [acceleratedStep]
      have hpar : acceleratedOrbit 0 k % 2 = 0 := by simp [ih.1]
      constructor
      · rw [acceleratedOrbit_succ, ih.1, hstep]
      · rw [cycleOdds_succ_of_even hpar, ih.2]

/-- Cast of an even accelerated step to `ℤ`. -/
theorem acceleratedStep_castZ_of_even {n : ℕ} (h : n % 2 = 0) :
    (acceleratedStep n : ℤ) = (n : ℤ) / 2 := by
  simp only [acceleratedStep, h, ↓reduceIte]
  exact Int.natCast_div _ _

/-- Cast of an odd accelerated step to `ℤ`. -/
theorem acceleratedStep_castZ_of_odd {n : ℕ} (h : n % 2 ≠ 0) :
    (acceleratedStep n : ℤ) = (3 * (n : ℤ) + 1) / 2 := by
  simp only [acceleratedStep, h, ↓reduceIte]
  rw [Int.natCast_div]
  norm_cast

/-- Exact integer doubling equation for an even accelerated step. -/
theorem two_mul_acceleratedStep_castZ_of_even {n : ℕ} (h : n % 2 = 0) :
    2 * (acceleratedStep n : ℤ) = (n : ℤ) := by
  rw [acceleratedStep_castZ_of_even h]
  apply Int.mul_ediv_cancel'
  apply Int.dvd_of_emod_eq_zero
  exact_mod_cast h

/-- Exact integer doubling equation for an odd accelerated step. -/
theorem two_mul_acceleratedStep_castZ_of_odd {n : ℕ} (h : n % 2 ≠ 0) :
    2 * (acceleratedStep n : ℤ) = 3 * (n : ℤ) + 1 := by
  rw [acceleratedStep_castZ_of_odd h]
  apply Int.mul_ediv_cancel'
  have hdiv : 2 ∣ 3 * n + 1 := by omega
  exact_mod_cast hdiv

/-- The odd step of the trivial cycle based at `1` occurs at time zero. -/
theorem trivial_cycle_one_odd_step_at_zero :
    acceleratedOrbit 1 0 = 1 ∧ acceleratedOrbit 1 0 % 2 ≠ 0 ∧
      cycleCorrectionZ 1 1 = 3 * cycleCorrectionZ 1 0 + 2 ^ 0 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleCorrectionZ]

/-- After starting the same cycle at `2`, its odd step occurs at time one. -/
theorem trivial_cycle_two_odd_step_at_one :
    acceleratedOrbit 2 1 = 1 ∧ acceleratedOrbit 2 1 % 2 ≠ 0 ∧
      cycleCorrectionZ 2 2 = 3 * cycleCorrectionZ 2 1 + 2 ^ 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleCorrectionZ]

/-- Exact values on the trivial cycle starting at its odd point. -/
theorem trivial_cycle_from_one :
    acceleratedOrbit 1 2 = 1 ∧ cycleOdds 1 2 = 1 ∧ cycleCorrection 1 2 = 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds, cycleCorrection]

/-- Exact values on the same cycle starting at its even point. -/
theorem trivial_cycle_from_two :
    acceleratedOrbit 2 2 = 2 ∧ cycleOdds 2 2 = 1 ∧ cycleCorrection 2 2 = 2 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds, cycleCorrection]

def oddCount (n k : ℕ) : ℕ := cycleOdds n k


/-- A prefix with an odd step has strictly positive correction. -/
theorem cycleCorrection_pos_of_cycleOdds_pos {n k : ℕ}
    (hS : 0 < cycleOdds n k) : 0 < cycleCorrection n k := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleCorrection_succ_of_even h]
        apply ih
        simpa [cycleOdds_succ_of_even h] using hS
      · rw [cycleCorrection_succ_of_odd h]
        positivity

/-- A simple explicit linear bound on the recursive correction. -/
theorem cycleCorrection_le (n : ℕ) (k : ℕ) :
    cycleCorrection n k ≤ (3 ^ cycleOdds n k - 1) * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleCorrection_succ_of_even h, cycleOdds_succ_of_even h]
        have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
        exact ih.trans (Nat.mul_le_mul_left _ hpow)
      · rw [cycleCorrection_succ_of_odd h, cycleOdds_succ_of_odd h]
        have h3 : 0 < 3 ^ cycleOdds n k := pow_pos (by norm_num) _
        have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
        calc
          3 * cycleCorrection n k + 2 ^ k ≤
              3 * ((3 ^ cycleOdds n k - 1) * 2 ^ k) + 2 ^ k :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 3 ih) _
          _ = (3 ^ (cycleOdds n k + 1) - 2) * 2 ^ k := by
            rw [pow_succ]
            have h32 : 2 ≤ 3 ^ cycleOdds n k * 3 := by nlinarith
            zify [h3, h32]
            ring
          _ ≤ (3 ^ (cycleOdds n k + 1) - 1) * 2 ^ (k + 1) := by
            have hA : (3 ^ (cycleOdds n k + 1) - 2) * 2 ^ k ≤
                (3 ^ (cycleOdds n k + 1) - 1) * 2 ^ k :=
              Nat.mul_le_mul_right _ (by omega)
            exact hA.trans (Nat.mul_le_mul_left _ hpow)

/-- The correction of a single-odd-step prefix is a power of two with the
exponent given by the time of that step. -/
theorem exists_correction_eq_two_pow_of_cycleOdds_eq_one {n k : ℕ}
    (hS : cycleOdds n k = 1) :
    ∃ i : ℕ, i < k ∧ cycleCorrection n k = 2 ^ i := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h] at hS
        obtain ⟨i, hi, hc⟩ := ih hS
        exact ⟨i, by omega, by rwa [cycleCorrection_succ_of_even h]⟩
      · rw [cycleOdds_succ_of_odd h] at hS
        have hprev : cycleOdds n k = 0 := by omega
        have hc : cycleCorrection n k = 0 :=
          cycleCorrection_eq_zero_of_cycleOdds_eq_zero hprev
        refine ⟨k, by omega, ?_⟩
        rw [cycleCorrection_succ_of_odd h, hc]
        simp

/-- Classification of all single-odd-step closed orbits. -/
theorem single_odd_cycle_classify {n k : ℕ} (_hn : 0 < n) (_hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : cycleOdds n k = 1) :
    ∃ i : ℕ, i < k ∧ cycleCorrection n k = 2 ^ i ∧
      (2 ^ k - 3) * n = 2 ^ i := by
  obtain ⟨i, hi, hc⟩ := exists_correction_eq_two_pow_of_cycleOdds_eq_one hS
  have heq := cycle_eq_sub hcycle
  rw [hS, hc] at heq
  exact ⟨i, hi, hc, heq⟩

/-- All single-odd-step closed orbits are the two trivial witnesses. -/
theorem single_odd_cycle_values {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : cycleOdds n k = 1) :
    ∃ i : ℕ, i < k ∧ ((n = 1 ∧ i = 0) ∨ (n = 2 ∧ i = 1)) := by
  obtain ⟨i, hi, hc, heq⟩ := single_odd_cycle_classify hn hk hcycle hS
  have hk2 : 2 ≤ k := by
    by_contra hnot
    have hk1 : k = 1 := by omega
    subst k
    have hpos : 0 < 2 ^ i := pow_pos (by norm_num) _
    omega
  have hdvd : (2 ^ k - 3) ∣ 2 ^ i := ⟨n, heq.symm⟩
  obtain ⟨r, hr, hpow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hodd : ¬ Even (2 ^ r) := by
    rw [← hpow]
    have hkpow : 2 ^ k % 2 = 0 := by
      exact Nat.even_iff.mp (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    have h2k : 2 ^ k % 2 = 0 := hkpow
    have h3odd : (2 ^ k - 3) % 2 = 1 := by
      have hge : 4 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) hk2
        norm_num at this
        exact this
      omega
    simp [h3odd, Nat.odd_iff]
  have hr0 : r = 0 := by
    by_contra hr
    exact hodd (Nat.even_pow.mpr ⟨even_two, hr⟩)
  subst r
  simp at hpow
  have hkval : 2 ^ k = 4 := by omega
  have hk' : k = 2 := by
    exact Nat.pow_right_injective (by norm_num) hkval
  subst k
  have hi' : i = 0 ∨ i = 1 := by omega
  refine ⟨i, hi, ?_⟩
  have hnval : n = 2 ^ i := by
    norm_num at heq
    exact heq
  rcases hi' with rfl | rfl
  · left
    norm_num at hnval
    exact ⟨hnval, rfl⟩
  · right
    norm_num at hnval
    exact ⟨hnval, rfl⟩


/-- Oddness selects the unique single-odd-step witness `n = 1`. -/
theorem single_odd_cycle_eq_one_of_odd {n k : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) (hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : cycleOdds n k = 1) : n = 1 := by
  obtain ⟨i, hi, hvalues⟩ := single_odd_cycle_values hn hk hcycle hS
  rcases hvalues with h1 | h2
  · exact h1.1
  · norm_num [h2.1] at hodd

/-- The positive Diophantine denominator associated with a closed orbit. -/
def diophantineLambda (k S : ℕ) : ℤ := (2 : ℤ) ^ k - (3 : ℤ) ^ S

/-- With at least one odd step, the denominator is a strictly positive integer. -/
theorem diophantineLambda_pos {n k : ℕ} (hn : 0 < n) (_hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    1 ≤ diophantineLambda k (cycleOdds n k) := by
  have hc : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hgap : (3 : ℝ) ^ cycleOdds n k < (2 : ℝ) ^ k :=
    (cycleCorrection_pos_iff_gap_pos hn hcycle).mp hc
  have hgapZ : (3 : ℤ) ^ cycleOdds n k < (2 : ℤ) ^ k := by
    exact_mod_cast hgap
  unfold diophantineLambda
  omega

/-- Explicit upper bound for the starting point of a closed orbit. -/
theorem cycle_le_correction_ratio {n k : ℕ} (hn : 0 < n) (_hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    (n : ℝ) ≤ (((3 ^ cycleOdds n k - 1) * 2 ^ k : ℕ) : ℝ) /
      ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
  have hcpos : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hgap : 0 < (2 : ℝ) ^ k - 3 ^ cycleOdds n k :=
    sub_pos.mpr ((cycleCorrection_pos_iff_gap_pos hn hcycle).mp hcpos)
  have heq := cycle_eq_sub_real hcycle
  have hc : cycleCorrection n k ≤ (3 ^ cycleOdds n k - 1) * 2 ^ k :=
    cycleCorrection_le n k
  have hcR : (cycleCorrection n k : ℝ) ≤
      (((3 ^ cycleOdds n k - 1) * 2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hdiv : (n : ℝ) = (cycleCorrection n k : ℝ) /
      ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
    apply (eq_div_iff (ne_of_gt hgap)).2
    nlinarith
  rw [hdiv]
  exact div_le_div_of_nonneg_right hcR hgap.le


/-- Sharp subtraction-free bound for the actual accelerated-orbit correction. -/
theorem cycleCorrection_scaled_bound (n : ℕ) (k : ℕ) :
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
      3 ^ cycleOdds n k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h, cycleCorrection_succ_of_even h]
        calc
          2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ (k + 1)) ≤
              2 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            nlinarith [Nat.zero_le (2 ^ cycleOdds n k * cycleCorrection n k)]
          _ ≤ 2 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 3 ^ cycleOdds n k * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring
      · rw [cycleOdds_succ_of_odd h, cycleCorrection_succ_of_odd h]
        calc
          2 ^ (cycleOdds n k + 1) *
                (3 * cycleCorrection n k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            ring
          _ ≤ 6 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 6 ih
          _ = 3 ^ (cycleOdds n k + 1) * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring

/-- Conventional form of the sharp correction bound, with `S ≤ k` discharged. -/
theorem cycleCorrection_bound (n : ℕ) (k : ℕ) :
    cycleCorrection n k + 2 ^ k ≤
      3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ cycleOdds n k) _ (by positivity)
  calc
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
        3 ^ cycleOdds n k * 2 ^ k := cycleCorrection_scaled_bound n k
    _ = 2 ^ cycleOdds n k *
        (3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k)) := by
      have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      ring

/-- Sharp upper bound for a closed orbit, using the positive Diophantine gap. -/
theorem cycle_le_sharp_correction_ratio {n k : ℕ} (hn : 0 < n) (_hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    (n : ℝ) ≤ (3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) /
      ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
  have hcpos : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hgap : 0 < (2 : ℝ) ^ k - 3 ^ cycleOdds n k :=
    sub_pos.mpr ((cycleCorrection_pos_iff_gap_pos hn hcycle).mp hcpos)
  have heq := cycle_eq_sub_real hcycle
  have hc := cycleCorrection_bound n k
  have hcR : (cycleCorrection n k : ℝ) + 2 ^ k ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hdiv : (n : ℝ) = (cycleCorrection n k : ℝ) /
      ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
    apply (eq_div_iff (ne_of_gt hgap)).2
    nlinarith
  rw [hdiv]
  have hle : (cycleCorrection n k : ℝ) ≤
      (((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ)) := by
    have hnonneg : 0 ≤ (2 : ℝ) ^ k := by positivity
    linarith
  exact div_le_div_of_nonneg_right hle hgap.le
end CollatzDiophantineRigidity

namespace CollatzLevel6Integration
/-!
# Level 6 integration helpers: rational slopes and logarithmic cycle errors

This autonomous component uses only Mathlib. It proves reductions from an
integer cycle equation; it does not assert the Collatz conjecture. The
numerator-one estimate is explicitly conditional on `C ≤ 3^S`.
-/



noncomputable section

/-- The real ratio usually denoted `log 2 / log 3`. -/
def logTwoOverLogThree : ℝ := Real.log 2 / Real.log 3

/-- The signed logarithmic gap associated with exponents `k` and `S`. -/
def cycleLogGap (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- The rational slope `S / k`, before casting it to a real number. -/
def rationalSlope (S k : ℕ) : ℚ := (S : ℚ) / (k : ℚ)

@[simp] theorem ratCast_rationalSlope (S k : ℕ) :
    ((rationalSlope S k : ℚ) : ℝ) = (S : ℝ) / (k : ℝ) := by
  norm_num [rationalSlope]

/-- Reduction can only decrease the denominator of the presentation `S / k`. -/
theorem rationalSlope_den_dvd (S k : ℕ) : (rationalSlope S k).den ∣ k := by
  have h := Rat.den_dvd (S : ℤ) (k : ℤ)
  rw [Rat.divInt_eq_div] at h
  apply Int.ofNat_dvd.mp
  simpa only [Int.cast_natCast, rationalSlope] using h

theorem rationalSlope_den_le (S k : ℕ) (hk : 0 < k) :
    (rationalSlope S k).den ≤ k :=
  Nat.le_of_dvd hk (rationalSlope_den_dvd S k)

/-- For a coprime presentation, the reduced denominator is exactly `k`. -/
theorem rationalSlope_den_eq_of_coprime {S k : ℕ} (hk : 0 < k)
    (hcoprime : Nat.Coprime S k) : (rationalSlope S k).den = k := by
  have h := Rat.den_div_eq_of_coprime (a := (S : ℤ)) (b := (k : ℤ))
    (by exact_mod_cast hk) (by simpa using hcoprime)
  apply Nat.cast_injective (R := ℤ)
  simpa only [Int.cast_natCast, rationalSlope] using h

/-- Positivity of the denominator logarithm, in a reusable form. -/
theorem logThree_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem logThree_ne_zero : Real.log 3 ≠ 0 := ne_of_gt logThree_pos

/-- Expand the gap as the logarithm of the exact power ratio. -/
theorem cycleLogGap_eq_log_div (k S : ℕ) :
    cycleLogGap k S = Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rfl

/-- Exact rational-slope error formula; no correction bound is needed. -/
theorem logRatio_sub_slope (k S : ℕ) (hk : 0 < k) :
    logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ) =
      cycleLogGap k S / ((k : ℝ) * Real.log 3) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [ratCast_rationalSlope]
  unfold logTwoOverLogThree cycleLogGap
  field_simp [ne_of_gt hkR, logThree_ne_zero]

/-- A strict power inequality is exactly the sign input for the logarithmic
gap. -/
theorem cycleLogGap_pos_of_power_lt {k S : ℕ}
    (hpow : (3 : ℝ) ^ S < (2 : ℝ) ^ k) : 0 < cycleLogGap k S := by
  rw [cycleLogGap_eq_log_div]
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ S)]
  simpa using hpow

/-- From `3^S < 2^k`, the rational slope is strictly below `log 2 / log 3`. -/
theorem slope_lt_logRatio_of_power_lt {k S : ℕ} (hk : 0 < k)
    (hpow : (3 : ℝ) ^ S < (2 : ℝ) ^ k) :
    ((rationalSlope S k : ℚ) : ℝ) < logTwoOverLogThree := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have heq := logRatio_sub_slope k S hk
  have hpos : 0 < cycleLogGap k S / ((k : ℝ) * Real.log 3) :=
    div_pos (cycleLogGap_pos_of_power_lt hpow) (mul_pos hkR logThree_pos)
  linarith

/-- The Level 3 logarithmic consequence of the integer cycle equation,
restated with the local gap definition. -/
theorem cycleLogGap_bounds_int {k S n : ℕ} {C : ℤ} (hk : 0 < k) (hn : 0 < n)
    (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    0 < cycleLogGap k S ∧
      cycleLogGap k S < (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hB : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) =
      (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hCR : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hne : (2 : ℕ) ^ k ≠ 3 ^ S := by
    intro h
    have hmod := congrArg (· % 2) h
    simp [Nat.pow_mod, Nat.ne_of_gt hk] at hmod
  have hneR : (2 : ℝ) ^ k ≠ (3 : ℝ) ^ S := by
    exact_mod_cast hne
  have hBA_le : (3 : ℝ) ^ S ≤ (2 : ℝ) ^ k := by
    apply le_of_mul_le_mul_right _ hnR
    rw [hcycleR]
    exact le_add_of_nonneg_right hCR
  have hBA : (3 : ℝ) ^ S < (2 : ℝ) ^ k :=
    lt_of_le_of_ne hBA_le (Ne.symm hneR)
  have hx : (1 : ℝ) < (2 : ℝ) ^ k / (3 : ℝ) ^ S := by
    rw [lt_div_iff₀ hB]
    simpa using hBA
  have hlog := Real.log_lt_sub_one_of_pos
    (div_pos hA hB) (ne_of_gt hx)
  have hratio : (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) =
      (2 : ℝ) ^ k / (3 : ℝ) ^ S - 1 := by
    field_simp
    nlinarith
  have hlogform : Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      cycleLogGap k S := by
    symm
    exact cycleLogGap_eq_log_div k S
  rw [hratio, ← hlogform]
  exact ⟨Real.log_pos hx, hlog⟩

/-- The integer cycle equation puts the rational slope strictly below
`log 2 / log 3`. -/
theorem cycle_slope_lt_logRatio_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    ((rationalSlope S k : ℚ) : ℝ) < logTwoOverLogThree := by
  obtain ⟨hgap, _⟩ := cycleLogGap_bounds_int hk hn hC hcycle
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < cycleLogGap k S / ((k : ℝ) * Real.log 3) :=
    div_pos hgap (mul_pos hkR logThree_pos)
  have heq := logRatio_sub_slope k S hk
  linarith

/-- Exact absolute-error formula, including its sign. -/
theorem cycle_abs_logRatio_sub_slope_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| =
      cycleLogGap k S / ((k : ℝ) * Real.log 3) := by
  obtain ⟨hgap, _⟩ := cycleLogGap_bounds_int hk hn hC hcycle
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [logRatio_sub_slope k S hk,
    abs_of_pos (div_pos hgap (mul_pos hkR logThree_pos))]

/-- The valid correction-dependent error estimate. -/
theorem cycle_logRatio_error_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      (C : ℝ) / (((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3)) := by
  obtain ⟨hgap, hbound⟩ := cycleLogGap_bounds_int hk hn hC hcycle
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [cycle_abs_logRatio_sub_slope_int hk hn hC hcycle]
  calc
    cycleLogGap k S / ((k : ℝ) * Real.log 3) <
        ((C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S)) /
          ((k : ℝ) * Real.log 3) :=
      div_lt_div_of_pos_right hbound (mul_pos hkR logThree_pos)
    _ = (C : ℝ) / (((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3)) := by
      rw [div_div]

/-- A denominator-free sufficient condition for the Legendre target. It keeps
the correction factor and is equivalent, after positive cross multiplication,
to `n > 2*k*C / (3^S*log 3)`. -/
theorem logRatio_error_lt_legendre_of_threshold {k S n : ℕ} {C : ℝ}
    (hk : 0 < k) (hn : 0 < n)
    (hthreshold : 2 * (k : ℝ) * C <
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3)
    (herror : |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      C / (((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3))) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hleft : 0 < ((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3) := by
    positivity
  have hright : 0 < 2 * (k : ℝ) ^ 2 := by positivity
  apply herror.trans
  rw [div_lt_div_iff₀ hleft hright]
  have hmul := mul_lt_mul_of_pos_left hthreshold hkR
  nlinarith

/-- The general correction-dependent Legendre error reduction. -/
theorem cycle_legendre_error_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hthreshold : 2 * (k : ℝ) * (C : ℝ) <
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
  exact logRatio_error_lt_legendre_of_threshold hk hn hthreshold
    (cycle_logRatio_error_int hk hn hC hcycle)

/-- Conditional numerator-one estimate. The extra hypothesis `C ≤ 3^S` is
not derived from the sharp Level 3 correction bound. -/
theorem cycle_logRatio_error_lt_one_of_correction_le {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hsmall : (C : ℝ) ≤ (3 : ℝ) ^ S) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / ((n : ℝ) * (k : ℝ) * Real.log 3) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (cycle_logRatio_error_int hk hn hC hcycle).trans_le
  have hleft : 0 < ((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3) := by
    positivity
  have hright : 0 < (n : ℝ) * (k : ℝ) * Real.log 3 := by positivity
  rw [div_le_div_iff₀ hleft hright]
  have hmul := mul_le_mul_of_nonneg_left hsmall hright.le
  nlinarith

/-- Under `C ≤ 3^S`, the familiar threshold `n > 2*k/log 3` is sufficient for
Legendre's approximation hypothesis. -/
theorem cycle_legendre_error_of_correction_le {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hsmall : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hnlarge : 2 * (k : ℝ) / Real.log 3 < (n : ℝ)) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
  apply cycle_legendre_error_int hk hn hC hcycle
  have hbase : 2 * (k : ℝ) < (n : ℝ) * Real.log 3 :=
    (div_lt_iff₀ logThree_pos).mp hnlarge
  have hmul := mul_lt_mul_of_pos_right hbase (show (0 : ℝ) < 3 ^ S by positivity)
  have hsmallmul := mul_le_mul_of_nonneg_left hsmall
    (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
  nlinarith

/-- Pass from the natural presentation denominator `k` to the denominator of
the reduced rational. No coprimality hypothesis is needed. -/
theorem logRatio_legendre_error_reduced_denominator {k S : ℕ} (hk : 0 < k)
    (herror : |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2)) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * ((rationalSlope S k).den : ℝ) ^ 2) := by
  apply herror.trans_le
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hdR : (0 : ℝ) < (rationalSlope S k).den := by
    exact_mod_cast (rationalSlope S k).den_pos
  have hdk : ((rationalSlope S k).den : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast rationalSlope_den_le S k hk
  have hsquares : 2 * ((rationalSlope S k).den : ℝ) ^ 2 ≤
      2 * (k : ℝ) ^ 2 := by
    gcongr
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ) ^ 2)
    (by positivity : 0 < 2 * ((rationalSlope S k).den : ℝ) ^ 2)]
  nlinarith

/-- Direct application of the installed `Real.exists_convs_eq_rat` API, with
the fully correction-dependent threshold. -/
theorem cycle_exists_convs_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hthreshold : 2 * (k : ℝ) * (C : ℝ) <
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    ∃ j, (GenContFract.of logTwoOverLogThree).convs j =
      ((rationalSlope S k : ℚ) : ℝ) := by
  apply Real.exists_convs_eq_rat
  exact logRatio_legendre_error_reduced_denominator hk
    (cycle_legendre_error_int hk hn hC hcycle hthreshold)

/-- Numerator-one special case of the same convergent reduction. -/
theorem cycle_exists_convs_of_correction_le {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hsmall : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hnlarge : 2 * (k : ℝ) / Real.log 3 < (n : ℝ)) :
    ∃ j, (GenContFract.of logTwoOverLogThree).convs j =
      ((rationalSlope S k : ℚ) : ℝ) := by
  apply Real.exists_convs_eq_rat
  exact logRatio_legendre_error_reduced_denominator hk
    (cycle_legendre_error_of_correction_le hk hn hC hcycle hsmall hnlarge)

end
end CollatzLevel6Integration

namespace CollatzLevel6
/-!
Autonomous continued-fraction certificates for `log 2 / log 3`.
No Collatz cycle exclusion is asserted here.
-/

set_option exponentiation.threshold 60000
set_option maxRecDepth 1000000


/-- The logarithmic ratio occurring in the cycle equation. -/
noncomputable def logRatio : ℝ := Real.log 2 / Real.log 3

/-- A finite certified prefix of the regular continued-fraction algorithm.
The integer at each stage is the floor; the next stage is the reciprocal of
the fractional part. -/
inductive CFPrefix : ℝ → List ℤ → Prop
  | nil (x : ℝ) : CFPrefix x []
  | cons {x : ℝ} {a : ℤ} {l : List ℤ} :
      ⌊x⌋ = a → CFPrefix (Int.fract x)⁻¹ l → CFPrefix x (a :: l)

/-- Evaluate a finite regular continued fraction, with empty tail equal to zero. -/
def cfValue : List ℤ → ℚ
  | [] => 0
  | a :: l => (a : ℚ) + (cfValue l)⁻¹

namespace CFPrefix

theorem head_floor {x : ℝ} {a : ℤ} {l : List ℤ} (h : CFPrefix x (a :: l)) :
    ⌊x⌋ = a := by
  cases h with
  | cons ha _ => exact ha

theorem tail {x : ℝ} {a : ℤ} {l : List ℤ} (h : CFPrefix x (a :: l)) :
    CFPrefix (Int.fract x)⁻¹ l := by
  cases h with
  | cons _ htail => exact htail

theorem take {x : ℝ} {l : List ℤ} (h : CFPrefix x l) (n : ℕ) :
    CFPrefix x (l.take n) := by
  induction h generalizing n with
  | nil x => simpa using nil x
  | cons ha htail ih =>
      cases n with
      | zero => exact nil _
      | succ n => exact cons ha (ih n)

end CFPrefix

/-- A certified `(n+1)`-term prefix determines the `n`th rational convergent. -/
theorem convergent_eq_cfValue {x : ℝ} {a : ℤ} {l : List ℤ}
    (h : CFPrefix x (a :: l)) : x.convergent l.length = cfValue (a :: l) := by
  induction l generalizing x a with
  | nil =>
      cases h with
      | cons ha _ => simp [cfValue, ha]
  | cons b l ih =>
      cases h with
      | cons ha htail =>
          rw [List.length_cons, Real.convergent_succ, ha]
          have hnext := ih htail
          rw [hnext]
          rfl

/-- Positive coefficients after the head. This excludes artificial zero
continuations after a rational number has terminated. -/
def PositiveTail : List ℤ → Prop
  | [] => True
  | _ :: l => ∀ a ∈ l, 1 ≤ a

/-- Two real numbers with the same positive continued-fraction prefix transfer
that prefix to every intermediate real number. -/
theorem cfPrefix_of_between : ∀ {l : List ℤ}, PositiveTail l →
    ∀ {x y z : ℝ}, x ≤ y → y ≤ z → CFPrefix x l → CFPrefix z l → CFPrefix y l := by
  intro l
  induction l with
  | nil =>
      intro _ x y z _ _ _ _
      exact CFPrefix.nil y
  | cons a l ih =>
      intro hpos x y z hxy hyz hx hz
      have hax := hx.head_floor
      have haz := hz.head_floor
      have hlow : (a : ℝ) ≤ y := by
        calc
          (a : ℝ) ≤ x := by simpa [hax] using Int.floor_le x
          _ ≤ y := hxy
      have hupp : y < (a : ℝ) + 1 := by
        calc
          y ≤ z := hyz
          _ < (a : ℝ) + 1 := by simpa [haz] using Int.lt_floor_add_one z
      refine CFPrefix.cons (Int.floor_eq_iff.mpr ⟨hlow, hupp⟩) ?_
      cases l with
      | nil => exact CFPrefix.nil _
      | cons b m =>
          have hb : 1 ≤ b := hpos b (by simp)
          have hxb := hx.tail.head_floor
          have hzb := hz.tail.head_floor
          have hbx : (b : ℝ) ≤ (Int.fract x)⁻¹ := by
            simpa [hxb] using Int.floor_le (Int.fract x)⁻¹
          have hbz : (b : ℝ) ≤ (Int.fract z)⁻¹ := by
            simpa [hzb] using Int.floor_le (Int.fract z)⁻¹
          have hbR : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le Int.zero_lt_one hb)
          have htx : 0 < (Int.fract x)⁻¹ := lt_of_lt_of_le hbR hbx
          have htz : 0 < (Int.fract z)⁻¹ := lt_of_lt_of_le hbR hbz
          have hfx : 0 < Int.fract x := inv_pos.mp htx
          have hfz : 0 < Int.fract z := inv_pos.mp htz
          have hfxy : Int.fract x ≤ Int.fract y := by
            simp only [Int.fract, hax, Int.floor_eq_iff.mpr ⟨hlow, hupp⟩]
            exact sub_le_sub_right hxy _
          have hfyz : Int.fract y ≤ Int.fract z := by
            simp only [Int.fract, Int.floor_eq_iff.mpr ⟨hlow, hupp⟩, haz]
            exact sub_le_sub_right hyz _
          have hfy : 0 < Int.fract y := lt_of_lt_of_le hfx hfxy
          have hzy : (Int.fract z)⁻¹ ≤ (Int.fract y)⁻¹ :=
            inv_le_inv₀ hfz hfy |>.mpr hfyz
          have hyx : (Int.fract y)⁻¹ ≤ (Int.fract x)⁻¹ :=
            inv_le_inv₀ hfy hfx |>.mpr hfxy
          exact ih (fun c hc => hpos c (by simp [hc])) hzy hyx hz.tail hx.tail

/-- The first eleven partial quotients of `log 2 / log 3`. -/
def logPrefix : List ℤ := [0, 1, 1, 1, 2, 2, 3, 1, 5, 2, 23]

/-- The lower bracket has the desired finite continued-fraction prefix. -/
theorem cfPrefix_lower : CFPrefix (15601 / 24727 : ℝ) logPrefix := by
  unfold logPrefix
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  exact CFPrefix.nil _

/-- The upper rational bracket has the same certified finite prefix. -/
theorem cfPrefix_upper : CFPrefix (31867 / 50508 : ℝ) logPrefix := by
  unfold logPrefix
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  exact CFPrefix.nil _

/-- Exact integer power comparisons imply lower rational bounds on the logarithmic ratio. -/
theorem logRatio_gt_of_threePow_lt_twoPow {p q : ℕ} (hq : 0 < q)
    (h : 3 ^ p < 2 ^ q) : (p : ℝ) / q < logRatio := by
  have hR : (3 : ℝ) ^ p < (2 : ℝ) ^ q := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ p) hR
  rw [Real.log_pow, Real.log_pow] at hl
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  unfold logRatio
  rw [div_lt_div_iff₀ hqR hlog3]
  nlinarith

/-- Exact integer power comparisons imply upper rational bounds on the logarithmic ratio. -/
theorem logRatio_lt_of_twoPow_lt_threePow {p q : ℕ} (hq : 0 < q)
    (h : 2 ^ q < 3 ^ p) : logRatio < (p : ℝ) / q := by
  have hR : (2 : ℝ) ^ q < (3 : ℝ) ^ p := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ q) hR
  rw [Real.log_pow, Real.log_pow] at hl
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  unfold logRatio
  rw [div_lt_div_iff₀ hlog3 hqR]
  nlinarith

theorem logRatio_lower_bracket : (15601 : ℝ) / 24727 < logRatio := by
  apply logRatio_gt_of_threePow_lt_twoPow (by norm_num)
  decide

theorem logRatio_upper_bracket : logRatio < (31867 : ℝ) / 50508 := by
  apply logRatio_lt_of_twoPow_lt_threePow (by norm_num)
  decide

/-- The eleven requested partial quotients are certified for `GenContFract.of`. -/
theorem cfPrefix_logRatio : CFPrefix logRatio logPrefix := by
  exact cfPrefix_of_between (l := logPrefix) (x := (15601 : ℝ) / 24727)
    (y := logRatio) (z := (31867 : ℝ) / 50508)
    (by norm_num [PositiveTail, logPrefix])
    logRatio_lower_bracket.le logRatio_upper_bracket.le cfPrefix_lower cfPrefix_upper

/-- Transfer a certified prefix to Mathlib's `GenContFract.of` convergents. -/
theorem convs_eq_cfValue {x : ℝ} {a : ℤ} {l : List ℤ}
    (h : CFPrefix x (a :: l)) :
    (GenContFract.of x).convs l.length = (cfValue (a :: l) : ℝ) := by
  rw [Real.convs_eq_convergent, convergent_eq_cfValue h]

/-- The requested convergents, in Mathlib's indexing (the head has index zero). -/
theorem convs_logRatio_0 :
    (GenContFract.of logRatio).convs 0 = ((0 / 1 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 1) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_1 :
    (GenContFract.of logRatio).convs 1 = ((1 / 1 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 2) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_2 :
    (GenContFract.of logRatio).convs 2 = ((1 / 2 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 3) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_3 :
    (GenContFract.of logRatio).convs 3 = ((2 / 3 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 4) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_4 :
    (GenContFract.of logRatio).convs 4 = ((5 / 8 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 5) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_5 :
    (GenContFract.of logRatio).convs 5 = ((12 / 19 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 6) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_6 :
    (GenContFract.of logRatio).convs 6 = ((41 / 65 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 7) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_7 :
    (GenContFract.of logRatio).convs 7 = ((53 / 84 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 8) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_8 :
    (GenContFract.of logRatio).convs 8 = ((306 / 485 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 9) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_9 :
    (GenContFract.of logRatio).convs 9 = ((665 / 1054 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 10) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_10 :
    (GenContFract.of logRatio).convs 10 = ((15601 / 24727 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 11) using 1 <;>
    norm_num [logPrefix, cfValue]

/-- The reduced denominator of a natural-number quotient divides the original
positive denominator; no coprimality assumption is needed. -/
theorem den_natCast_div_dvd (S k : ℕ) : ((S : ℚ) / (k : ℚ)).den ∣ k := by
  have h : ((Rat.divInt (S : ℤ) (k : ℤ)).den : ℤ) ∣ (k : ℤ) := Rat.den_dvd _ _
  have hn : (Rat.divInt (S : ℤ) (k : ℤ)).den ∣ k := by exact_mod_cast h
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hn

/-- Legendre's theorem for an unreduced natural-number quotient. A bound using
`k` is stronger than the installed theorem's bound using `q.den`. -/
theorem exists_convs_eq_natCast_div {ξ : ℝ} (S k : ℕ) (hk : 0 < k)
    (h : |ξ - (((S : ℚ) / (k : ℚ)) : ℝ)| < 1 / (2 * (k : ℝ) ^ 2)) :
    ∃ n, (GenContFract.of ξ).convs n = (((S : ℚ) / (k : ℚ)) : ℝ) := by
  have h' : |ξ - ((((S : ℚ) / (k : ℚ)) : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using h
  have hd : ((S : ℚ) / (k : ℚ)).den ∣ k := den_natCast_div_dvd S k
  have hdle : ((S : ℚ) / (k : ℚ)).den ≤ k := Nat.le_of_dvd hk hd
  have hdpos : (0 : ℝ) < ((S : ℚ) / (k : ℚ)).den := by
    exact_mod_cast ((S : ℚ) / (k : ℚ)).den_pos
  have hdleR : (((S : ℚ) / (k : ℚ)).den : ℝ) ≤ k := by exact_mod_cast hdle
  have hsq : 2 * (((S : ℚ) / (k : ℚ)).den : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by
    nlinarith
  have hfrac : 1 / (2 * (k : ℝ) ^ 2) ≤
      1 / (2 * (((S : ℚ) / (k : ℚ)).den : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hsq
  obtain ⟨n, hn⟩ := Real.exists_convs_eq_rat (ξ := ξ)
    (q := (S : ℚ) / (k : ℚ)) (lt_of_lt_of_le h' hfrac)
  refine ⟨n, ?_⟩
  simpa only [Rat.cast_div, Rat.cast_natCast] using hn

/-- Exact division identity for the logarithmic error. -/
theorem logRatio_sub_natCast_div {S k : ℕ} (hk : 0 < k) :
    logRatio - (S : ℝ) / (k : ℝ) =
      ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) /
        ((k : ℝ) * Real.log 3) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hlog3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold logRatio
  field_simp

/-- Conditional Legendre reduction from the exact Level 3 logarithmic gap.
The scale hypothesis is equivalent to comparing the correction-factor error
with `1 / (2*k^2)`; it deliberately retains `C` and `3^S`. -/
theorem exists_convs_of_log_gap_of_scale {S k n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n)
    (hgap0 : 0 < (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3)
    (hgap : (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
      (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S))
    (hscale : 2 * (C : ℝ) * (k : ℝ) ≤
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    ∃ j, (GenContFract.of logRatio).convs j = (((S : ℚ) / (k : ℚ)) : ℝ) := by
  apply exists_convs_eq_natCast_div S k hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < (k : ℝ) * Real.log 3 := mul_pos hkR hlog3
  rw [show (((S : ℚ) / (k : ℚ)) : ℝ) = (S : ℝ) / (k : ℝ) by
    simp only [Rat.cast_natCast]]
  rw [logRatio_sub_natCast_div hk, abs_of_pos (div_pos hgap0 hden)]
  calc
    ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) /
          ((k : ℝ) * Real.log 3) <
        ((C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S)) /
          ((k : ℝ) * Real.log 3) :=
      div_lt_div_of_pos_right hgap hden
    _ = (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S * ((k : ℝ) * Real.log 3)) :=
      div_div _ _ _
    _ ≤ 1 / (2 * (k : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hs := mul_le_mul_of_nonneg_right hscale hkR.le
      nlinarith

/-- The simplified threshold is valid only with an independent correction
comparison `C ≤ 3^S`. The weaker, commonly quoted `n*log 3 > 2*k` implies the
non-strict scale hypothesis used here. -/
theorem exists_convs_of_log_gap_of_correction_le {S k n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n)
    (hgap0 : 0 < (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3)
    (hgap : (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
      (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S))
    (hC : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hthreshold : 2 * (k : ℝ) ≤ (n : ℝ) * Real.log 3) :
    ∃ j, (GenContFract.of logRatio).convs j = (((S : ℚ) / (k : ℚ)) : ℝ) := by
  apply exists_convs_of_log_gap_of_scale hk hn hgap0 hgap
  have h₁ := mul_le_mul_of_nonneg_right hC
    (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hthreshold
    (show (0 : ℝ) ≤ (3 : ℝ) ^ S by positivity)
  nlinarith
end CollatzLevel6

namespace CollatzLevel6LiteratureAudit
/-!
# Level 6 literature/API audit

This autonomous file checks the installed Legendre API and formalizes the
fourfold trivial-cycle counterexample to inferring `Δ < 1 / n` from minimality
of the starting value alone.  It makes no assertion about nontrivial cycles.
-/




/-- The exact installed Legendre interface, restated as a checked alias. -/
theorem legendre_of_exact_hypothesis {ξ : ℝ} {q : ℚ}
    (h : |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2)) :
    ∃ j, (GenContFract.of ξ).convs j = (q : ℝ) :=
  Real.exists_convs_eq_rat h

/-- Local copy of the Terras accelerated map, used only for the counterexample. -/
def auditStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Local accelerated orbit, with time zero equal to the starting point. -/
def auditOrbit (n : ℕ) (k : ℕ) : ℕ := auditStep^[k] n

/-- Number of odd steps in the audited prefix. -/
def auditOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => auditOdds n k + if auditOrbit n k % 2 = 0 then 0 else 1

/-- Integer-free natural correction, with the same recurrence as Level 3. -/
def auditCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if auditOrbit n k % 2 = 0 then auditCorrection n k
      else 3 * auditCorrection n k + 2 ^ k

theorem auditOrbit_succ (n k : ℕ) :
    auditOrbit n (k + 1) = auditStep (auditOrbit n k) := by
  exact Function.iterate_succ_apply' auditStep k n

/-- The fourfold trivial orbit is closed, has four odd steps and correction 175. -/
theorem fourfold_trivial_cycle_data :
    auditOrbit 1 8 = 1 ∧ auditOdds 1 8 = 4 ∧ auditCorrection 1 8 = 175 := by
  norm_num [auditOrbit_succ, auditOrbit, auditOdds, auditCorrection, auditStep]

/-- The starting value 1 is the minimum of this closed-orbit prefix. -/
theorem one_le_fourfold_trivial_prefix {j : ℕ} (hj : j < 8) :
    1 ≤ auditOrbit 1 j := by
  interval_cases j <;>
    norm_num [auditOrbit_succ, auditOrbit, auditStep]

/-- The unit-numerator estimate fails even at the global minimum: here `1/n = 1`. -/
theorem fourfold_trivial_gap_gt_one :
    1 < (8 : ℝ) * Real.log 2 - (4 : ℝ) * Real.log 3 := by
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- The same counterexample after dividing by `k * log 3`: the proposed
unit-numerator error estimate is strictly reversed. -/
theorem fourfold_trivial_scaled_error_gt_unit :
    1 / ((1 : ℝ) * 8 * Real.log 3) <
      Real.log 2 / Real.log 3 - (4 : ℝ) / 8 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h := div_lt_div_of_pos_right fourfold_trivial_gap_gt_one
    (show 0 < (8 : ℝ) * Real.log 3 by positivity)
  have hid : Real.log 2 / Real.log 3 - (4 : ℝ) / 8 =
      ((8 : ℝ) * Real.log 2 - (4 : ℝ) * Real.log 3) /
        ((8 : ℝ) * Real.log 3) := by
    field_simp [ne_of_gt hlog3]
  rw [hid]
  simpa using h

/-- The corresponding exact integer cycle equation, `(256 - 81) * 1 = 175`. -/
theorem fourfold_trivial_integer_equation :
    ((2 : ℤ) ^ 8 - 3 ^ 4) * (1 : ℤ) = (175 : ℤ) := by
  norm_num

/-- Sharp correction bound from Level 3, instantiated at the same counterexample. -/
theorem fourfold_trivial_correction_bound :
    auditCorrection 1 8 + 2 ^ 8 ≤ 3 ^ 4 * 2 ^ (8 - 4) := by
  norm_num [auditOrbit_succ, auditOrbit, auditCorrection, auditStep]
end CollatzLevel6LiteratureAudit

namespace CollatzLevel6Correction
/-!
# Sharp correction bounds for accelerated-Collatz parity words

An odd step at time `i` updates the correction by `c ↦ 3 * c + 2 ^ i`;
an even step leaves it unchanged. The scaled Level 3 correction bound is
attained by every word consisting of an even prefix followed by an odd suffix.
Consequently the bound is optimal for every pair `(k, S)` with `S ≤ k`.

The final closed-orbit estimate retains the `+ 2 ^ k` on the left of the
correction bound. Dropping that summand gives a strictly weaker numerator.
No claim about existence or nonexistence of Collatz cycles is made.
-/


/-- Number of odd steps in a finite Boolean parity word. -/
def oddCount (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCount ω k + if ω k then 1 else 0

/-- The Böhm--Sontacchi additive correction of a finite parity word. -/
def correction (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if ω k then 3 * correction ω k + 2 ^ k else correction ω k

@[simp] theorem oddCount_zero (ω : ℕ → Bool) : oddCount ω 0 = 0 := rfl

@[simp] theorem correction_zero (ω : ℕ → Bool) : correction ω 0 = 0 := rfl

theorem oddCount_succ (ω : ℕ → Bool) (k : ℕ) :
    oddCount ω (k + 1) = oddCount ω k + if ω k then 1 else 0 := rfl

theorem correction_succ (ω : ℕ → Bool) (k : ℕ) :
    correction ω (k + 1) =
      if ω k then 3 * correction ω k + 2 ^ k else correction ω k := rfl

theorem oddCount_succ_of_odd (ω : ℕ → Bool) {k : ℕ} (hk : ω k = true) :
    oddCount ω (k + 1) = oddCount ω k + 1 := by
  simp [oddCount_succ, hk]

theorem oddCount_succ_of_even (ω : ℕ → Bool) {k : ℕ} (hk : ω k = false) :
    oddCount ω (k + 1) = oddCount ω k := by
  simp [oddCount_succ, hk]

theorem correction_succ_of_odd (ω : ℕ → Bool) {k : ℕ} (hk : ω k = true) :
    correction ω (k + 1) = 3 * correction ω k + 2 ^ k := by
  simp [correction_succ, hk]

theorem correction_succ_of_even (ω : ℕ → Bool) {k : ℕ} (hk : ω k = false) :
    correction ω (k + 1) = correction ω k := by
  simp [correction_succ, hk]

theorem oddCount_le_length (ω : ℕ → Bool) (k : ℕ) : oddCount ω k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [oddCount_succ]
      split <;> omega

theorem oddCount_eq_zero_of_all_even (ω : ℕ → Bool) {k : ℕ}
    (h : ∀ i < k, ω i = false) : oddCount ω k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk : ω k = false := h k (Nat.lt_succ_self k)
      have hprev : oddCount ω k = 0 :=
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
      rw [oddCount_succ_of_even ω hk, hprev]

theorem correction_eq_zero_of_all_even (ω : ℕ → Bool) {k : ℕ}
    (h : ∀ i < k, ω i = false) : correction ω k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk : ω k = false := h k (Nat.lt_succ_self k)
      have hprev : correction ω k = 0 :=
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
      rw [correction_succ_of_even ω hk, hprev]

/-- Every odd entry is followed only by odd entries in the prefix. -/
def OddSuffix (ω : ℕ → Bool) (k : ℕ) : Prop :=
  ∀ {i j : ℕ}, i < j → j < k → ω i = true → ω j = true

theorem all_even_of_oddCount_eq_zero (ω : ℕ → Bool) {k : ℕ}
    (h : oddCount ω k = 0) : ∀ i < k, ω i = false := by
  induction k with
  | zero => intros i hi; omega
  | succ k ih =>
      have hk : ω k = false := by
        apply Bool.eq_false_of_not_eq_true
        intro hktrue
        rw [oddCount_succ_of_odd ω hktrue] at h
        omega
      have hprev : oddCount ω k = 0 := by rwa [oddCount_succ_of_even ω hk] at h
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
      · exact ih hprev i hik
      · exact hk

theorem correction_pos_of_oddCount_pos (ω : ℕ → Bool) {k : ℕ}
    (hS : 0 < oddCount ω k) : 0 < correction ω k := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases hk : ω k = true
      · rw [correction_succ_of_odd ω hk]
        positivity
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        rw [correction_succ_of_even ω hkfalse]
        apply ih
        rwa [oddCount_succ_of_even ω hkfalse] at hS

theorem oddSuffix_succ_of_odd (ω : ℕ → Bool) {k : ℕ} (hk : ω k = true) :
    OddSuffix ω (k + 1) ↔ OddSuffix ω k := by
  constructor
  · intro h i j hij hjk hwi
    exact h hij (Nat.lt_trans hjk (Nat.lt_succ_self k)) hwi
  · intro h i j hij hjk hwi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hj | rfl
    · exact h hij hj hwi
    · exact hk

theorem oddSuffix_succ_of_even (ω : ℕ → Bool) {k : ℕ} (hk : ω k = false) :
    OddSuffix ω (k + 1) ↔ ∀ i < k, ω i = false := by
  constructor
  · intro h i hi
    apply Bool.eq_false_of_not_eq_true
    intro hwi
    have hlast := h hi (Nat.lt_succ_self k) hwi
    rw [hk] at hlast
    contradiction
  · intro h i j hij hjk hwi
    have hik : i < k := by omega
    have hi := h i hik
    rw [hwi] at hi
    contradiction

/-- The word whose entries from time `d` onwards are odd. -/
def suffixFrom (d : ℕ) (i : ℕ) : Bool := decide (d ≤ i)

@[simp] theorem suffixFrom_apply (d i : ℕ) : suffixFrom d i = decide (d ≤ i) := rfl

theorem oddCount_suffixFrom_self (d : ℕ) : oddCount (suffixFrom d) d = 0 := by
  apply oddCount_eq_zero_of_all_even
  intro i hi
  simp [suffixFrom, Nat.not_le.mpr hi]

theorem correction_suffixFrom_self (d : ℕ) : correction (suffixFrom d) d = 0 := by
  apply correction_eq_zero_of_all_even
  intro i hi
  simp [suffixFrom, Nat.not_le.mpr hi]

/-- Exact correction and odd count for `d` even steps followed by `r` odd steps. -/
theorem suffixFrom_eval (d r : ℕ) :
    oddCount (suffixFrom d) (d + r) = r ∧
      correction (suffixFrom d) (d + r) + 2 ^ (d + r) = 3 ^ r * 2 ^ d := by
  induction r with
  | zero =>
      constructor
      · simpa using oddCount_suffixFrom_self d
      · simp only [Nat.add_zero, pow_zero, one_mul]
        rw [correction_suffixFrom_self]
        simp
  | succ r ih =>
      have hbit : suffixFrom d (d + r) = true := by simp [suffixFrom]
      have hlen : d + (r + 1) = (d + r) + 1 := by omega
      constructor
      · rw [hlen, oddCount_succ_of_odd _ hbit, ih.1]
      · rw [hlen, correction_succ_of_odd _ hbit]
        calc
          3 * correction (suffixFrom d) (d + r) + 2 ^ (d + r) + 2 ^ (d + r + 1) =
              3 * (correction (suffixFrom d) (d + r) + 2 ^ (d + r)) := by
                simp only [pow_succ]
                ring
          _ = 3 * (3 ^ r * 2 ^ d) := by rw [ih.2]
          _ = 3 ^ (r + 1) * 2 ^ d := by simp only [pow_succ]; ring

/-- Subtraction-free scaled correction bound, identical in form to Level 3. -/
theorem correction_scaled_bound (ω : ℕ → Bool) (k : ℕ) :
    2 ^ oddCount ω k * (correction ω k + 2 ^ k) ≤ 3 ^ oddCount ω k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hk : ω k = true
      · rw [oddCount_succ_of_odd ω hk, correction_succ_of_odd ω hk]
        calc
          2 ^ (oddCount ω k + 1) *
                (3 * correction ω k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                simp only [pow_succ]
                ring
          _ ≤ 6 * (3 ^ oddCount ω k * 2 ^ k) := Nat.mul_le_mul_left 6 ih
          _ = 3 ^ (oddCount ω k + 1) * 2 ^ (k + 1) := by
                simp only [pow_succ]
                ring
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        rw [oddCount_succ_of_even ω hkfalse, correction_succ_of_even ω hkfalse]
        calc
          2 ^ oddCount ω k * (correction ω k + 2 ^ (k + 1)) ≤
              2 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                simp only [pow_succ]
                nlinarith [Nat.zero_le (2 ^ oddCount ω k * correction ω k)]
          _ ≤ 2 * (3 ^ oddCount ω k * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 3 ^ oddCount ω k * 2 ^ (k + 1) := by
                simp only [pow_succ]
                ring

/-- Conventional form of the correction bound. -/
theorem correction_bound (ω : ℕ → Bool) (k : ℕ) :
    correction ω k + 2 ^ k ≤ 3 ^ oddCount ω k * 2 ^ (k - oddCount ω k) := by
  have hcount : oddCount ω k ≤ k := oddCount_le_length ω k
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ oddCount ω k) _ (by positivity)
  calc
    2 ^ oddCount ω k * (correction ω k + 2 ^ k) ≤ 3 ^ oddCount ω k * 2 ^ k :=
      correction_scaled_bound ω k
    _ = 2 ^ oddCount ω k * (3 ^ oddCount ω k * 2 ^ (k - oddCount ω k)) := by
      have hpow : 2 ^ oddCount ω k * 2 ^ (k - oddCount ω k) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      ring

/-- Equality in the scaled bound characterizes precisely the words whose odd
entries form a suffix. In particular, an even step after a positive correction
makes the inequality strict. -/
theorem correction_scaled_bound_eq_iff_oddSuffix (ω : ℕ → Bool) (k : ℕ) :
    2 ^ oddCount ω k * (correction ω k + 2 ^ k) = 3 ^ oddCount ω k * 2 ^ k ↔
      OddSuffix ω k := by
  induction k with
  | zero => simp [OddSuffix]
  | succ k ih =>
      by_cases hk : ω k = true
      · rw [oddCount_succ_of_odd ω hk, correction_succ_of_odd ω hk,
          oddSuffix_succ_of_odd ω hk, ← ih]
        constructor
        · intro h
          have hmul :
              6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) =
                6 * (3 ^ oddCount ω k * 2 ^ k) := by
            calc
              6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) =
                  2 ^ (oddCount ω k + 1) *
                    (3 * correction ω k + 2 ^ k + 2 ^ (k + 1)) := by
                      simp only [pow_succ]
                      ring
              _ = 3 ^ (oddCount ω k + 1) * 2 ^ (k + 1) := h
              _ = 6 * (3 ^ oddCount ω k * 2 ^ k) := by
                      simp only [pow_succ]
                      ring
          omega
        · intro h
          calc
            2 ^ (oddCount ω k + 1) * (3 * correction ω k + 2 ^ k + 2 ^ (k + 1)) =
                6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                  simp only [pow_succ]
                  ring
            _ = 6 * (3 ^ oddCount ω k * 2 ^ k) := by rw [h]
            _ = 3 ^ (oddCount ω k + 1) * 2 ^ (k + 1) := by
                  simp only [pow_succ]
                  ring
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        rw [oddCount_succ_of_even ω hkfalse, correction_succ_of_even ω hkfalse,
          oddSuffix_succ_of_even ω hkfalse]
        constructor
        · intro h
          have hcount : oddCount ω k = 0 := by
            by_contra hne
            have hS : 0 < oddCount ω k := Nat.pos_of_ne_zero hne
            have hC : 0 < correction ω k := correction_pos_of_oddCount_pos ω hS
            have hpow : 0 < 2 ^ oddCount ω k := pow_pos (by norm_num) _
            have hprev := correction_scaled_bound ω k
            have hlt : 2 ^ oddCount ω k * (correction ω k + 2 ^ (k + 1)) <
                3 ^ oddCount ω k * 2 ^ (k + 1) := by
              calc
                2 ^ oddCount ω k * (correction ω k + 2 ^ (k + 1)) <
                    2 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                      simp only [pow_succ]
                      nlinarith [Nat.mul_pos hpow hC]
                _ ≤ 2 * (3 ^ oddCount ω k * 2 ^ k) := Nat.mul_le_mul_left 2 hprev
                _ = 3 ^ oddCount ω k * 2 ^ (k + 1) := by
                      simp only [pow_succ]
                      ring
            exact (Nat.ne_of_lt hlt) h
          exact all_even_of_oddCount_eq_zero ω hcount
        · intro h
          have hcount : oddCount ω k = 0 := oddCount_eq_zero_of_all_even ω h
          have hC : correction ω k = 0 := correction_eq_zero_of_all_even ω h
          simp [hcount, hC]

/-- Equality in the conventional bound has the same odd-suffix characterization. -/
theorem correction_bound_eq_iff_oddSuffix (ω : ℕ → Bool) (k : ℕ) :
    correction ω k + 2 ^ k = 3 ^ oddCount ω k * 2 ^ (k - oddCount ω k) ↔
      OddSuffix ω k := by
  have hcount : oddCount ω k ≤ k := oddCount_le_length ω k
  have hpow : 2 ^ oddCount ω k * 2 ^ (k - oddCount ω k) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  constructor
  · intro h
    apply (correction_scaled_bound_eq_iff_oddSuffix ω k).mp
    calc
      2 ^ oddCount ω k * (correction ω k + 2 ^ k) =
          2 ^ oddCount ω k * (3 ^ oddCount ω k * 2 ^ (k - oddCount ω k)) := by rw [h]
      _ = 3 ^ oddCount ω k * 2 ^ k := by rw [← hpow]; ring
  · intro h
    have hs := (correction_scaled_bound_eq_iff_oddSuffix ω k).mpr h
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ oddCount ω k)
    calc
      2 ^ oddCount ω k * (correction ω k + 2 ^ k) = 3 ^ oddCount ω k * 2 ^ k := hs
      _ = 2 ^ oddCount ω k * (3 ^ oddCount ω k * 2 ^ (k - oddCount ω k)) := by
        rw [← hpow]
        ring

/-- The conventional correction bound is equality for every even-prefix/odd-suffix word. -/
theorem correction_bound_attained (d r : ℕ) :
    correction (suffixFrom d) (d + r) + 2 ^ (d + r) =
      3 ^ oddCount (suffixFrom d) (d + r) *
        2 ^ ((d + r) - oddCount (suffixFrom d) (d + r)) := by
  have h := suffixFrom_eval d r
  rw [h.1]
  simpa using h.2

/-- The scaled bound is likewise attained for every `d` and `r`. -/
theorem correction_scaled_bound_attained (d r : ℕ) :
    2 ^ oddCount (suffixFrom d) (d + r) *
        (correction (suffixFrom d) (d + r) + 2 ^ (d + r)) =
      3 ^ oddCount (suffixFrom d) (d + r) * 2 ^ (d + r) := by
  have h := suffixFrom_eval d r
  rw [h.1, h.2, pow_add]
  ring

/-- An explicit optimality/cancellation witness: `C = 20 > 3 ^ S = 9`. -/
theorem correction_20_gt_three_pow_oddCount :
    correction (suffixFrom 2) 4 = 20 ∧
      oddCount (suffixFrom 2) 4 = 2 ∧
      3 ^ oddCount (suffixFrom 2) 4 < correction (suffixFrom 2) 4 := by
  norm_num [correction, oddCount, suffixFrom]

/-- Positive closed equations inherit the sharper numerator `B - 2 ^ k`.
This is a statement about the supplied equation and correction bound, not an
assertion that any nontrivial closed Collatz orbit exists. -/
theorem closed_eq_sharp_ratio_of_bound {k S n C B : ℕ} (hn : 0 < n) (hC : 0 < C)
    (hcycle : 2 ^ k * n = 3 ^ S * n + C) (hbound : C + 2 ^ k ≤ B) :
    (n : ℝ) ≤ ((B : ℝ) - 2 ^ k) / ((2 : ℝ) ^ k - 3 ^ S) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) = 3 ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hBA : (3 : ℝ) ^ S < (2 : ℝ) ^ k := by
    apply lt_of_mul_lt_mul_right _ hnR.le
    calc
      (3 : ℝ) ^ S * (n : ℝ) < (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) :=
        lt_add_of_pos_right _ hCR
      _ = (2 : ℝ) ^ k * (n : ℝ) := hcycleR.symm
  have hgap : 0 < (2 : ℝ) ^ k - 3 ^ S := sub_pos.mpr hBA
  have hdiv : (n : ℝ) = (C : ℝ) / ((2 : ℝ) ^ k - 3 ^ S) := by
    apply (eq_div_iff (ne_of_gt hgap)).2
    nlinarith
  have hboundR : (C : ℝ) + 2 ^ k ≤ (B : ℝ) := by exact_mod_cast hbound
  rw [hdiv]
  apply div_le_div_of_nonneg_right _ hgap.le
  linarith

/-- Division-free form of the same sharp closed-equation estimate. -/
theorem closed_eq_sharp_mul_of_bound {k S n C B : ℕ}
    (hcycle : 2 ^ k * n = 3 ^ S * n + C) (hbound : C + 2 ^ k ≤ B) :
    (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) + 2 ^ k ≤ (B : ℝ) := by
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) = 3 ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hboundR : (C : ℝ) + 2 ^ k ≤ (B : ℝ) := by exact_mod_cast hbound
  nlinarith
end CollatzLevel6Correction

namespace CollatzDiophantineRigidity
/-!
# A sharper use of the Level 3 correction bound

`cycle_le_sharp_correction_ratio` discards the nonnegative summand `2 ^ k`
when it turns `C + 2 ^ k ≤ B` into `C ≤ B`.  The theorems below retain it.
They are conditional on the same actual closed orbit as in Level 3 and do not
assert any new cycle-exclusion result.
-/


/-- Sharp closed-orbit ratio with the `2 ^ k` correction term retained. -/
theorem cycle_le_sharp_correction_ratio_sub_two_pow {n k : ℕ} (hn : 0 < n) (_hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    (n : ℝ) ≤
      (((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) - 2 ^ k) /
        ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
  have hcpos : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hgap : 0 < (2 : ℝ) ^ k - 3 ^ cycleOdds n k :=
    sub_pos.mpr ((cycleCorrection_pos_iff_gap_pos hn hcycle).mp hcpos)
  have heq := cycle_eq_sub_real hcycle
  have hcR : (cycleCorrection n k : ℝ) + 2 ^ k ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) := by
    exact_mod_cast cycleCorrection_bound n k
  have hdiv : (n : ℝ) = (cycleCorrection n k : ℝ) /
      ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
    apply (eq_div_iff (ne_of_gt hgap)).2
    nlinarith
  rw [hdiv]
  apply div_le_div_of_nonneg_right _ hgap.le
  linarith

/-- The retained term is an explicit additive improvement over the original
Level 3 sharp ratio bound. -/
theorem cycle_add_two_pow_div_gap_le_original_ratio {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    (n : ℝ) + (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) /
        ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
  have h := cycle_le_sharp_correction_ratio_sub_two_pow hn hk hcycle hS
  calc
    (n : ℝ) + (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) ≤
        (((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) - 2 ^ k) /
            ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) +
          (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := add_le_add_left h _
    _ = ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) /
        ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by rw [sub_div]; ring

/-- Division-free sharp form. Positivity is not needed for this algebraic consequence. -/
theorem cycle_mul_gap_add_two_pow_le_sharp {n k : ℕ}
    (hcycle : acceleratedOrbit n k = n) :
    (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) + 2 ^ k ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) := by
  have heq := cycle_eq_sub_real hcycle
  have hcR : (cycleCorrection n k : ℝ) + 2 ^ k ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) := by
    exact_mod_cast cycleCorrection_bound n k
  nlinarith

/-- The Level 3 bound is attained by an actual orbit prefix, not just an
abstract parity word.  This prefix is not a closed cycle. -/
theorem actual_prefix_correction_bound_attained :
    acceleratedOrbit 12 4 = 8 ∧ cycleOdds 12 4 = 2 ∧ cycleCorrection 12 4 = 20 ∧
      cycleCorrection 12 4 + 2 ^ 4 = 3 ^ cycleOdds 12 4 * 2 ^ (4 - cycleOdds 12 4) ∧
      3 ^ cycleOdds 12 4 < cycleCorrection 12 4 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds, cycleCorrection]
end CollatzDiophantineRigidity

namespace CollatzLevel6BitBalance
/-!
# Exact block bit-length balance for accelerated Collatz steps

For a positive starting value, let `S` be the number of odd steps and let `N`
count the odd steps at which `3*x+1` does **not** reach the next binary
threshold.  The exact invariant proved below is

  `size (orbit n k) + k + N = size n + 2*S`.

There is no subtraction in any statement.  The familiar upper bound, its
all-odd-overflow equality case, and the no-odd-overflow formula are immediate
corollaries.  Nothing here asserts convergence or excludes a Collatz cycle.
-/


/-- The Terras accelerated map, exactly as in Levels 3 and 5. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Number of odd steps before time `k`; this recursion matches Level 3. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

/-- An odd step whose output does not cross the next binary threshold. -/
def IsOddNonoverflow (x : ℕ) : Prop :=
  x % 2 = 1 ∧ 3 * x + 1 < 2 ^ (Nat.size x + 1)

instance isOddNonoverflowDecidable (x : ℕ) : Decidable (IsOddNonoverflow x) := by
  unfold IsOddNonoverflow
  infer_instance

/-- Number of odd nonoverflow steps before time `k`. -/
def oddNonoverflows (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddNonoverflows n k + if IsOddNonoverflow (acceleratedOrbit n k) then 1 else 0

@[simp] theorem oddNonoverflows_zero (n : ℕ) : oddNonoverflows n 0 = 0 := rfl

/-- Every odd step in the prefix crosses the next binary threshold. -/
def AllOddOverflow (n : ℕ) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → acceleratedOrbit n j % 2 = 1 →
    2 ^ (Nat.size (acceleratedOrbit n j) + 1) ≤ 3 * acceleratedOrbit n j + 1

/-- No odd step in the prefix crosses the next binary threshold. -/
def NoOddOverflow (n : ℕ) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → acceleratedOrbit n j % 2 = 1 →
    3 * acceleratedOrbit n j + 1 < 2 ^ (Nat.size (acceleratedOrbit n j) + 1)

/-! ## Positivity and exact one-step size equations -/

theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h <;> omega

theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

theorem two_mul_acceleratedStep_of_even {n : ℕ} (hn : n % 2 = 0) :
    2 * acceleratedStep n = n := by
  unfold acceleratedStep
  rw [if_pos hn]
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  have h := Nat.div_mul_cancel hdiv
  omega

theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    2 * acceleratedStep n = 3 * n + 1 := by
  unfold acceleratedStep
  rw [if_neg (by omega)]
  have hdiv : 2 ∣ 3 * n + 1 := by omega
  have h := Nat.div_mul_cancel hdiv
  omega

/-- Positive halving decreases size by one, expressed only with addition. -/
theorem size_acceleratedStep_add_one_of_even_pos {n : ℕ} (hn : 0 < n)
    (heven : n % 2 = 0) :
    Nat.size (acceleratedStep n) + 1 = Nat.size n := by
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
  have htwo : 2 ≤ n := by omega
  have hqpos : 0 < n / 2 := Nat.div_pos htwo (by norm_num)
  have hmul : n / 2 * 2 = n := Nat.div_mul_cancel hdiv
  have hsize : Nat.size n = Nat.size (n / 2) + 1 := by
    calc
      Nat.size n = Nat.size (n / 2 * 2) := congrArg Nat.size hmul.symm
      _ = Nat.size (n / 2) + 1 := by
        simpa [Nat.shiftLeft_eq_mul_pow] using
          (Nat.size_shiftLeft (m := n / 2) (Nat.ne_of_gt hqpos) 1)
  have hstep : acceleratedStep n = n / 2 := by simp [acceleratedStep, heven]
  rw [hstep, hsize]

/-- An odd accelerated step strictly increases its input. -/
theorem lt_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    n < acceleratedStep n := by
  have hdouble := two_mul_acceleratedStep_of_odd hn
  omega

/-- The size after an odd step lies between `L` and `L+1`. -/
theorem size_acceleratedStep_bounds_of_odd_pos {n : ℕ} (_hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size n ≤ Nat.size (acceleratedStep n) ∧
      Nat.size (acceleratedStep n) ≤ Nat.size n + 1 := by
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hgrow := lt_acceleratedStep_of_odd hodd
  have hlower : Nat.size n ≤ Nat.size (acceleratedStep n) :=
    Nat.size_le_size (Nat.le_of_lt hgrow)
  have hnlt : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have hpow : 2 * 2 ^ (Nat.size n + 1) = 4 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hupperlt : acceleratedStep n < 2 ^ (Nat.size n + 1) := by
    omega
  exact ⟨hlower, Nat.size_le.mpr hupperlt⟩

/-- Overflow is exactly the size-increasing odd alternative. -/
theorem size_acceleratedStep_of_odd_overflow {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) (hoverflow : 2 ^ (Nat.size n + 1) ≤ 3 * n + 1) :
    Nat.size (acceleratedStep n) = Nat.size n + 1 := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hle : 2 ^ Nat.size n ≤ acceleratedStep n := by omega
  have hlt : Nat.size n < Nat.size (acceleratedStep n) := Nat.lt_size.mpr hle
  omega

/-- Nonoverflow is exactly the size-preserving odd alternative. -/
theorem size_acceleratedStep_of_odd_nonoverflow {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) (hnonoverflow : 3 * n + 1 < 2 ^ (Nat.size n + 1)) :
    Nat.size (acceleratedStep n) = Nat.size n := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hlt : acceleratedStep n < 2 ^ Nat.size n := by omega
  have hle : Nat.size (acceleratedStep n) ≤ Nat.size n := Nat.size_le.mpr hlt
  omega

/-! ## Prefix recurrences -/

theorem cycleOdds_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  simp [cycleOdds, h]

theorem cycleOdds_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 1) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]

theorem oddNonoverflows_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    oddNonoverflows n (k + 1) = oddNonoverflows n k := by
  have hnot : ¬ IsOddNonoverflow (acceleratedOrbit n k) := by
    rintro ⟨hodd, _⟩
    omega
  simp [oddNonoverflows, hnot]

theorem oddNonoverflows_succ_of_overflow {n k : ℕ}
    (hodd : acceleratedOrbit n k % 2 = 1)
    (hoverflow : 2 ^ (Nat.size (acceleratedOrbit n k) + 1) ≤
      3 * acceleratedOrbit n k + 1) :
    oddNonoverflows n (k + 1) = oddNonoverflows n k := by
  have hnot : ¬ IsOddNonoverflow (acceleratedOrbit n k) := by
    rintro ⟨_, hnonoverflow⟩
    omega
  simp [oddNonoverflows, hnot]

theorem oddNonoverflows_succ_of_nonoverflow {n k : ℕ}
    (hodd : acceleratedOrbit n k % 2 = 1)
    (hnonoverflow : 3 * acceleratedOrbit n k + 1 <
      2 ^ (Nat.size (acceleratedOrbit n k) + 1)) :
    oddNonoverflows n (k + 1) = oddNonoverflows n k + 1 := by
  have h : IsOddNonoverflow (acceleratedOrbit n k) := ⟨hodd, hnonoverflow⟩
  simp [oddNonoverflows, h]

/-! ## The exact block invariant and its consequences -/

/-- Exact block balance.  Each even step is tight, each odd overflow adds one
more bit than the odd-step allowance, and each odd nonoverflow leaves one unit
of deficit `N`. -/
theorem size_orbit_balance {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k + oddNonoverflows n k =
      Nat.size n + 2 * cycleOdds n k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkpos : 0 < acceleratedOrbit n k := acceleratedOrbit_pos hn k
      by_cases heven : acceleratedOrbit n k % 2 = 0
      · have hsize := size_acceleratedStep_add_one_of_even_pos hkpos heven
        rw [acceleratedOrbit_succ, cycleOdds_succ_of_even heven,
          oddNonoverflows_succ_of_even heven]
        omega
      · have hodd : acceleratedOrbit n k % 2 = 1 := by omega
        by_cases hoverflow : 2 ^ (Nat.size (acceleratedOrbit n k) + 1) ≤
            3 * acceleratedOrbit n k + 1
        · have hsize := size_acceleratedStep_of_odd_overflow hkpos hodd hoverflow
          rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd hodd,
            oddNonoverflows_succ_of_overflow hodd hoverflow]
          omega
        · have hnonoverflow : 3 * acceleratedOrbit n k + 1 <
              2 ^ (Nat.size (acceleratedOrbit n k) + 1) := by omega
          have hsize := size_acceleratedStep_of_odd_nonoverflow hkpos hodd hnonoverflow
          rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd hodd,
            oddNonoverflows_succ_of_nonoverflow hodd hnonoverflow]
          omega

/-- The requested non-truncated block upper bound. -/
theorem size_orbit_add_k_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k := by
  have h := size_orbit_balance hn k
  omega

/-- The nonoverflow count vanishes exactly when every odd prefix step overflows. -/
theorem oddNonoverflows_eq_zero_iff_allOddOverflow (n : ℕ) (k : ℕ) :
    oddNonoverflows n k = 0 ↔ AllOddOverflow n k := by
  induction k with
  | zero =>
      constructor
      · intro _ j hj
        exact (Nat.not_lt_zero j hj).elim
      · intro _
        rfl
  | succ k ih =>
      constructor
      · intro hzero
        have hprefixZero : oddNonoverflows n k = 0 := by
          simp only [oddNonoverflows] at hzero
          omega
        have hprefix : AllOddOverflow n k := ih.mp hprefixZero
        intro j hj hodd
        by_cases hjk : j = k
        · subst j
          by_contra hnot
          have hnonoverflow : 3 * acceleratedOrbit n k + 1 <
              2 ^ (Nat.size (acceleratedOrbit n k) + 1) := by omega
          have hnon : IsOddNonoverflow (acceleratedOrbit n k) := ⟨hodd, hnonoverflow⟩
          simp [oddNonoverflows, hnon] at hzero
        · exact hprefix j (by omega) hodd
      · intro hall
        have hprefix : AllOddOverflow n k := by
          intro j hj
          exact hall j (by omega)
        have hprefixZero : oddNonoverflows n k = 0 := ih.mpr hprefix
        have hnot : ¬ IsOddNonoverflow (acceleratedOrbit n k) := by
          rintro ⟨hodd, hnonoverflow⟩
          have hoverflow := hall k (by omega) hodd
          omega
        simp [oddNonoverflows, hnot, hprefixZero]

/-- Equality in the block bound holds exactly when every odd step overflows. -/
theorem size_orbit_add_k_eq_iff_allOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + 2 * cycleOdds n k ↔
      AllOddOverflow n k := by
  rw [← oddNonoverflows_eq_zero_iff_allOddOverflow]
  have h := size_orbit_balance hn k
  omega

/-- Equality in the block bound under the explicit overflow hypothesis. -/
theorem size_orbit_add_k_eq_of_allOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ)
    (hoverflow : AllOddOverflow n k) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + 2 * cycleOdds n k :=
  (size_orbit_add_k_eq_iff_allOddOverflow hn k).mpr hoverflow

/-- With no odd overflow, every odd step contributes exactly one to the
nonoverflow count. -/
theorem oddNonoverflows_eq_cycleOdds_of_noOddOverflow (n : ℕ) (k : ℕ)
    (hnonoverflow : NoOddOverflow n k) :
    oddNonoverflows n k = cycleOdds n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hprefix : NoOddOverflow n k := by
        intro j hj
        exact hnonoverflow j (by omega)
      have hlast := hnonoverflow k (by omega)
      by_cases heven : acceleratedOrbit n k % 2 = 0
      · rw [oddNonoverflows_succ_of_even heven, cycleOdds_succ_of_even heven]
        exact ih hprefix
      · have hodd : acceleratedOrbit n k % 2 = 1 := by omega
        have hno := hlast hodd
        rw [oddNonoverflows_succ_of_nonoverflow hodd hno,
          cycleOdds_succ_of_odd hodd, ih hprefix]

/-- Complementary exact formula when no odd step overflows. -/
theorem size_orbit_add_k_eq_of_noOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ)
    (hnonoverflow : NoOddOverflow n k) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + cycleOdds n k := by
  have h := size_orbit_balance hn k
  have hcount := oddNonoverflows_eq_cycleOdds_of_noOddOverflow n k hnonoverflow
  omega

/-! ## Concrete boundary and edge-case checks -/

theorem test_zero_time (n : ℕ) :
    Nat.size (acceleratedOrbit n 0) + 0 = Nat.size n + 2 * cycleOdds n 0 ∧
      oddNonoverflows n 0 = 0 ∧ AllOddOverflow n 0 ∧ NoOddOverflow n 0 := by
  refine ⟨by simp, rfl, ?_, ?_⟩
  · intro j hj
    exact (Nat.not_lt_zero j hj).elim
  · intro j hj
    exact (Nat.not_lt_zero j hj).elim

/-- Positivity is necessary: at zero the unguarded one-step block bound fails. -/
theorem test_zero_counterexample :
    ¬ (Nat.size (acceleratedOrbit 0 1) + 1 ≤ Nat.size 0 + 2 * cycleOdds 0 1) ∧
      ¬ (Nat.size (acceleratedOrbit 0 1) + 1 = Nat.size 0 + cycleOdds 0 1) := by
  decide

/-- At `n=1`, the first odd step is an equality-threshold overflow. -/
theorem test_one_allOddOverflow :
    AllOddOverflow 1 1 ∧
      Nat.size (acceleratedOrbit 1 1) + 1 = Nat.size 1 + 2 * cycleOdds 1 1 := by
  constructor
  · intro j hj hodd
    have hj0 : j = 0 := by omega
    subst j
    decide
  · decide

/-- At `n=9`, the first odd step is nonoverflow, and the block bound is strict. -/
theorem test_nine_noOddOverflow :
    NoOddOverflow 9 1 ∧
      Nat.size (acceleratedOrbit 9 1) + 1 = Nat.size 9 + cycleOdds 9 1 ∧
      Nat.size (acceleratedOrbit 9 1) + 1 < Nat.size 9 + 2 * cycleOdds 9 1 := by
  refine ⟨?_, by decide, by decide⟩
  intro j hj hodd
  have hj0 : j = 0 := by omega
  subst j
  decide

/-- A two-step no-overflow prefix includes a following even step. -/
theorem test_nine_two_steps :
    NoOddOverflow 9 2 ∧
      Nat.size (acceleratedOrbit 9 2) + 2 = Nat.size 9 + cycleOdds 9 2 := by
  refine ⟨?_, by decide⟩
  intro j hj hodd
  have hjcases : j = 0 ∨ j = 1 := by omega
  rcases hjcases with rfl | rfl
  · decide
  · have heven : acceleratedOrbit 9 1 % 2 = 0 := by decide
    omega
end CollatzLevel6BitBalance

namespace CollatzLevel78Architecture
/-!
# An honest Level 6 / Level 7 / Level 8 architecture

This file is autonomous and uses only `Mathlib`. It proves a conditional
closure, not the Collatz conjecture. The new Level 6 input contains only
finite-prefix rigidity. The penultimate Level 7 package contains explicit
small-height, large-height convergent, and large-height nonconvergent cycle
exclusions, together with the two complementary Lyapunov inputs.

In particular, convergent-only cycle exclusion is not presented as full cycle
exclusion. Small height means that some forward orbit value is below the given
bound, not that a period is small. It is a separate case even when the cycle
also has a convergent-period ratio. Large-height cycles whose every closed-
period ratio is nonconvergent form the remaining explicit residual.

Likewise, the Lyapunov input has a nonoverflow branch and an overflow fallback.
It would be incorrect to assume that every accelerated orbit is nonoverflow:
the theorem `three_not_noOddOverflowOrbit` below refutes that assertion at 3.
-/



open Filter Function

/-- The Terras--Lagarias accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ := acceleratedStep^[m] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n m : ℕ) :
    acceleratedOrbit n (m + 1) = acceleratedStep (acceleratedOrbit n m) := by
  exact Function.iterate_succ_apply' acceleratedStep m n

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- Number of odd terms among the first `N` accelerated iterates. -/
def oddCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (acceleratedOrbit n k) = true then 1 else 0

/-- The finite Cesàro mean of accelerated-orbit parity. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The logarithmic critical frequency. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- The upper accelerated odd-parity Cesàro frequency is below `thetaCrit`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < thetaCrit

/-- [H] Finite-prefix rigidity; no inhabitant is constructed here. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n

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

/-- Every positive periodic point belongs to the trivial two-cycle. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Actual strict descent at a strictly positive time. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- Exact absence of overflow at every odd step of one orbit. -/
def NoOddOverflowOrbit (n : ℕ) : Prop :=
  ∀ j : ℕ, acceleratedOrbit n j % 2 = 1 →
    3 * acceleratedOrbit n j + 1 < 2 ^ (Nat.size (acceleratedOrbit n j) + 1)

/-- [H] Complementary Lyapunov obligations. The first field covers orbits
with no odd overflow; the second explicitly covers every other orbit. -/
structure NonoverflowLyapunovInput : Prop where
  nonoverflow_descent : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n →
    NoOddOverflowOrbit n →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n
  overflow_descent : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n →
    ¬ NoOddOverflowOrbit n →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

/-- A ratio arising from an actual closed accelerated-orbit period. -/
def ClosedPeriodRatio (n k S : ℕ) : Prop :=
  0 < k ∧ acceleratedOrbit n k = n ∧ S = oddCount n k

/-- Membership of a natural ratio with positive denominator among the
convergents of `log 2 / log 3`. The guard excludes the total-division collapse
`S / 0 = 0` in `ℚ`. -/
def IsLogTwoDivLogThreeConvergent (S k : ℕ) : Prop :=
  0 < k ∧ ∃ j : ℕ, (GenContFract.of thetaCrit).convs j =
    (((S : ℚ) / (k : ℚ) : ℚ) : ℝ)

/-- The point has some actual closed period whose odd-count ratio is a
convergent. Using some (not necessarily minimal) period is intentional. -/
def ConvergentPeriodicPoint (n : ℕ) : Prop :=
  ∃ k S : ℕ, ClosedPeriodRatio n k S ∧ IsLogTwoDivLogThreeConvergent S k

/-- A positive periodic point has height at most `H` when some forward value
is at most `H`. This is cycle height, not a bound on any period. -/
def SmallHeightPeriodicPoint (H n : ℕ) : Prop :=
  PositivePeriodicPoint acceleratedStep n ∧ ∃ j : ℕ, acceleratedOrbit n j ≤ H

/-- [H] Separate small-height residual exclusion, irrespective of whether a
closed-period ratio is convergent. The positive cutoff prevents the degenerate
case `H = 0`, which would hold only because positive orbits never reach zero. -/
def SmallHeightResidualCycleExclusion (H : ℕ) : Prop :=
  0 < H ∧ ∀ n : ℕ, SmallHeightPeriodicPoint H n → n = 1 ∨ n = 2

/-- [H] Exclusion for large-height actual positive cycles with a convergent
period. The large-height premise is explicit so small-height cases cannot be
smuggled into a continued-fraction threshold argument. -/
def ConvergentCycleExclusion (H : ℕ) : Prop :=
  ∀ n : ℕ, PositivePeriodicPoint acceleratedStep n →
    ¬ SmallHeightPeriodicPoint H n → ConvergentPeriodicPoint n → n = 1 ∨ n = 2

/-- [H] The remaining large-height residual: actual positive cycles none of
whose closed periods has a convergent odd-count ratio. -/
def NonconvergentResidualCycleExclusion (H : ℕ) : Prop :=
  ∀ n : ℕ, PositivePeriodicPoint acceleratedStep n →
    ¬ SmallHeightPeriodicPoint H n → ¬ ConvergentPeriodicPoint n → n = 1 ∨ n = 2

/-- [H] New Level 6 input. Unlike the old Level 5 package, this structure does
not contain full positive-cycle exclusion or Lyapunov descent. -/
structure Level6_DiophantineContinuedFractionInput : Prop where
  finitePrefixRigidity : DiophantineFinitePrefixRigidity

/-- [H] Penultimate bridge at an explicit small-height cutoff. The three
cycle fields cover small height, large-height convergent, and large-height
nonconvergent cases. Any proposed subcritical residual follows this same case
split; subcriticality is not silently identified with small period. The
overflow field prevents the nonoverflow Lyapunov branch from being used
outside its domain. -/
structure Level7_PenultimateBakerConvergentBridge (H : ℕ) : Prop where
  smallHeightResidualCycleExclusion : SmallHeightResidualCycleExclusion H
  convergentCycleExclusion : ConvergentCycleExclusion H
  nonconvergentResidualCycleExclusion : NonconvergentResidualCycleExclusion H
  nonoverflowLyapunov : NonoverflowLyapunovInput

/-- The final positive Collatz statement. It is not asserted unconditionally. -/
def Level8_CompleteCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- Boundedness gives an ordered repetition in a deterministic orbit. -/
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

/-- Boundedness and full positive-cycle exclusion force an initially positive
orbit to reach `1`. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  rcases hcycles (T^[i] n) ⟨hi, p, hp, hper⟩ with hone | htwo'
  · exact ⟨i, hone⟩
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', htwo']
    exact htwo

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- Reaching a point with bounded orbit bounds the whole orbit, including its
finite prefix. -/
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

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Every accelerated iterate of a positive input is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 < acceleratedOrbit n m := by
  exact iterate_pos (fun _ h => acceleratedStep_pos h) hn m

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Reaching `1` is sufficient for accelerated-orbit boundedness. -/
theorem boundedOrbit_of_reachesOne {n : ℕ}
    (h : ReachesOne acceleratedStep n) : BoundedOrbit acceleratedStep n :=
  boundedOrbit_of_reaches_bounded h accelerated_one_bounded

/-- Well-founded positive-time descent gives boundedness. -/
theorem boundedOrbit_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1) (hdesc : StrictDescent T) :
    EveryPositiveOrbitBounded T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        rw [hdecomp, Function.iterate_add_apply]
        exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Conditional boundedness for the accelerated map from strict descent. -/
theorem collatz_bounded_of_strictDescent (hdesc : StrictDescent acceleratedStep) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded hdesc

/-- The complementary Lyapunov fields combine without any global nonoverflow
assumption. -/
theorem strictDescent_of_level6_and_level7 {H : ℕ}
    (h6 : Level6_DiophantineContinuedFractionInput)
    (h7 : Level7_PenultimateBakerConvergentBridge H) : StrictDescent acceleratedStep := by
  intro n hn
  have hfreq := h6.finitePrefixRigidity.below_threshold n hn
  by_cases hno : NoOddOverflowOrbit n
  · obtain ⟨N, hN, hdesc⟩ :=
      h7.nonoverflowLyapunov.nonoverflow_descent n hn hfreq hno
    exact ⟨N, by omega, hdesc⟩
  · obtain ⟨N, hN, hdesc⟩ :=
      h7.nonoverflowLyapunov.overflow_descent n hn hfreq hno
    exact ⟨N, by omega, hdesc⟩

/-- Small height, large-height convergent, and large-height nonconvergent
exclusions give full positive-cycle exclusion by an explicit three-way split. -/
theorem onlyTrivialPositiveCycles_of_level7 {H : ℕ}
    (h7 : Level7_PenultimateBakerConvergentBridge H) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro n hn
  by_cases hsmall : SmallHeightPeriodicPoint H n
  · exact h7.smallHeightResidualCycleExclusion.2 n hsmall
  by_cases hconv : ConvergentPeriodicPoint n
  · exact h7.convergentCycleExclusion n hn hsmall hconv
  · exact h7.nonconvergentResidualCycleExclusion n hn hsmall hconv

/-- Boundedness supplied by the new Level 6/7 interface. -/
theorem level6_and_level7_bounded {H : ℕ}
    (h6 : Level6_DiophantineContinuedFractionInput)
    (h7 : Level7_PenultimateBakerConvergentBridge H) :
    EveryPositiveOrbitBounded acceleratedStep :=
  collatz_bounded_of_strictDescent (strictDescent_of_level6_and_level7 h6 h7)

/-- **Conditional Level 6 and Level 7 imply Level 8.** The proof uses
finite-prefix rigidity, both Lyapunov branches, deterministic finite-orbit
repetition, and all three complementary cycle exclusions. -/
theorem level6_and_level7_implies_level8 {H : ℕ}
    (h6 : Level6_DiophantineContinuedFractionInput)
    (h7 : Level7_PenultimateBakerConvergentBridge H) :
    Level8_CompleteCollatzConjecture := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) (by omega)
    (level6_and_level7_bounded h6 h7 n (by omega))
    (onlyTrivialPositiveCycles_of_level7 h7) acceleratedStep_two

/-- The usual single Lyapunov implication is enough to construct the split
input; this is a convenience theorem, not an assertion that it holds. -/
theorem nonoverflowLyapunovInput_of_full
    (h : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n →
      ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n) : NonoverflowLyapunovInput := by
  exact ⟨fun n hn hfreq _ => h n hn hfreq,
    fun n hn hfreq _ => h n hn hfreq⟩

/-- Reaching `1` is immediate from `1`, at time zero. -/
theorem reachesOne_one : ReachesOne acceleratedStep 1 := ⟨0, rfl⟩

/-- Reaching `1` from `2` takes one accelerated step. -/
theorem reachesOne_two : ReachesOne acceleratedStep 2 := by
  exact ⟨1, acceleratedStep_two⟩

/-- The zero orbit is fixed. -/
theorem acceleratedOrbit_zero_start (m : ℕ) : acceleratedOrbit 0 m = 0 := by
  exact (show Function.IsFixedPt acceleratedStep 0 from acceleratedStep_zero).iterate m

/-- Zero never reaches `1`, so Level 8 must remain positive-only. -/
theorem zero_never_reachesOne : ¬ ReachesOne acceleratedStep 0 := by
  rintro ⟨k, hk⟩
  change acceleratedOrbit 0 k = 1 at hk
  rw [acceleratedOrbit_zero_start] at hk
  norm_num at hk

/-- A global no-odd-overflow premise would be false: the odd step at `3`
already has `3 * 3 + 1 = 10 ≥ 2 ^ (size 3 + 1) = 8`. -/
theorem three_not_noOddOverflowOrbit : ¬ NoOddOverflowOrbit 3 := by
  intro h
  have hodd : acceleratedOrbit 3 0 % 2 = 1 := by decide
  have hbound := h 0 hodd
  have hsize : Nat.size (acceleratedOrbit 3 0) = 2 := by decide
  rw [hsize] at hbound
  norm_num [acceleratedOrbit] at hbound
end CollatzLevel78Architecture

namespace CollatzLevel6SmallPeriod
/-!
# Certified small-period exclusion for the accelerated Collatz map

This file proves a finite theorem only. It does not assert exclusion of cycles of
arbitrary period, and therefore does not assert the Collatz conjecture.
-/


open CollatzDiophantineRigidity


/-- The sharp Level 3 correction-ratio bound gives a uniform bound `n ≤ 150`
for every positive closed orbit whose period is between one and twelve. -/
theorem cycle_le_150_of_period_le_12 {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hk12 : k ≤ 12) (hcycle : acceleratedOrbit n k = n) : n ≤ 150 := by
  have hS : 0 < cycleOdds n k := cycleOdds_pos_of_cycle hn hk hcycle
  have hSk : cycleOdds n k ≤ k := cycleOdds_le n k
  have hS12 : cycleOdds n k ≤ 12 := hSk.trans hk12
  have hbound := cycle_le_sharp_correction_ratio hn hk hcycle hS
  have hn150R : (n : ℝ) ≤ 150 := by
    interval_cases hSval : cycleOdds n k <;> interval_cases k <;>
      exact hbound.trans (by norm_num)
  exact_mod_cast hn150R

set_option maxRecDepth 100000 in
/-- A finite kernel-checked orbit certificate. `Fin` makes both quantifiers
finite; the proof uses ordinary kernel decision only. -/
theorem smallPeriod_fin_certificate :
    ∀ n : Fin 151, ∀ k : Fin 13,
      3 ≤ n.val → 1 ≤ k.val → acceleratedOrbit n.val k.val ≠ n.val := by
  set_option maxHeartbeats 1000000 in
    decide

/-- No value at least three lies on an accelerated positive cycle of period at
most twelve. The hypothesis is on the actual orbit, not merely on its affine
cycle equation. -/
theorem no_cycle_of_three_le_of_period_le_12 {n k : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hk12 : k ≤ 12) : acceleratedOrbit n k ≠ n := by
  intro hcycle
  have hn150 : n ≤ 150 :=
    cycle_le_150_of_period_le_12 (by omega) (by omega) hk12 hcycle
  have hcert := smallPeriod_fin_certificate
    (⟨n, by omega⟩ : Fin 151) (⟨k, by omega⟩ : Fin 13) hn hk
  exact hcert hcycle

/-- The finite exclusion preserves both one-odd-step representatives of the
trivial accelerated two-cycle. -/
theorem trivial_cycle_witnesses_preserved :
    (acceleratedOrbit 1 2 = 1 ∧ cycleOdds 1 2 = 1) ∧
      (acceleratedOrbit 2 2 = 2 ∧ cycleOdds 2 2 = 1) := by
  exact ⟨⟨trivial_cycle_from_one.1, trivial_cycle_from_one.2.1⟩,
    ⟨trivial_cycle_from_two.1, trivial_cycle_from_two.2.1⟩⟩

/-- The two trivial values are the only positive points having an accelerated
period between one and twelve. This does not exclude longer periods. -/
theorem eq_one_or_two_of_cycle_of_period_le_12 {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hk12 : k ≤ 12) (hcycle : acceleratedOrbit n k = n) :
    n = 1 ∨ n = 2 := by
  by_cases hn3 : 3 ≤ n
  · exact (no_cycle_of_three_le_of_period_le_12 hn3 hk hk12 hcycle).elim
  · omega
end CollatzLevel6SmallPeriod

namespace CollatzL6IndependentAudit
/-! Standalone aggregate of the four independently verified m6 audit modules. -/

/-! ## Source component: `Countermodels.lean` -/


/-!
# Independent Level 6 countermodels

This file is autonomous. It uses the same accelerated map and correction
recursion as Level 3, but in a fresh namespace. The main example is an actual
closed orbit, not merely an abstract Diophantine model.
-/



/-- The Terras accelerated map. -/
def step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Accelerated orbit, with time zero equal to the input. -/
def orbit (n : ℕ) (k : ℕ) : ℕ := step^[k] n

/-- Number of odd steps in a prefix. -/
def odds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => odds n k + if orbit n k % 2 = 0 then 0 else 1

/-- Exact additive correction from the Level 3 recursion. -/
def correction (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if orbit n k % 2 = 0 then correction n k
      else 3 * correction n k + 2 ^ k

/-- Positivity is preserved by the accelerated map. -/
theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  unfold step
  split_ifs <;> omega

/-- Every iterate of a positive input is positive. -/
theorem orbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < orbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [show orbit n (k + 1) = step (orbit n k) by
        exact Function.iterate_succ_apply' step k n]
      exact step_pos ih

/-- The length-four return based at `2`, with its exact parity count and
correction. This is the two-fold traversal of the usual trivial cycle. -/
theorem trivial_orbit_length_four :
    orbit 2 4 = 2 ∧ odds 2 4 = 2 ∧ correction 2 4 = 14 := by
  norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']

/-- Four traversals based at the global positive minimum `1`. Even a
minimal-element hypothesis therefore does not make the correction at most
`3 ^ S`. -/
theorem minimal_trivial_orbit_length_eight :
    orbit 1 8 = 1 ∧ odds 1 8 = 4 ∧ correction 1 8 = 175 ∧
    (∀ j, 1 ≤ orbit 1 j) ∧ ¬ 175 ≤ 3 ^ 4 ∧
    175 + 2 ^ 8 ≤ 3 ^ 4 * 2 ^ (8 - 4) := by
  refine ⟨?_, ?_, ?_, fun j => orbit_pos (by omega) j, by norm_num, by norm_num⟩
  · norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']
  · norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']
  · norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']

/-- All the hypotheses of the exact Level 3 logarithmic reduction and of its
sharp correction bound hold in the counterexample. -/
theorem trivial_orbit_level3_data :
    (2 : ℤ) ^ 4 * (2 : ℤ) = (3 : ℤ) ^ 2 * (2 : ℤ) + (14 : ℤ) ∧
    14 + 2 ^ 4 ≤ 3 ^ 2 * 2 ^ (4 - 2) ∧ (3 : ℕ) ^ 2 < 2 ^ 4 := by
  norm_num

/-- The sharp Level 3 inequality does **not** imply `C ≤ 3 ^ S`. -/
theorem sharp_correction_bound_does_not_bound_numerator_by_one :
    14 + 2 ^ 4 ≤ 3 ^ 2 * 2 ^ (4 - 2) ∧ ¬ 14 ≤ 3 ^ 2 := by
  norm_num

/-- Consequently the proposed numerator-one error estimate is false even for
an actual closed accelerated orbit. Here `S / k = 2 / 4` and `n = 2`. -/
theorem numerator_one_error_bound_false_on_actual_closed_orbit :
    ¬ (Real.log 2 / Real.log 3 - (2 : ℝ) / 4 <
      1 / ((2 : ℝ) * 4 * Real.log 3)) := by
  intro h
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hmul := mul_lt_mul_of_pos_right h h3pos
  have hleft :
      (Real.log 2 / Real.log 3 - (2 : ℝ) / 4) * Real.log 3 =
        Real.log 2 - (2 : ℝ) / 4 * Real.log 3 := by
    field_simp
  have hright :
      (1 / ((2 : ℝ) * 4 * Real.log 3)) * Real.log 3 = (1 : ℝ) / 8 := by
    field_simp
    norm_num
  rw [hleft, hright] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- The unmodified correction numerator does give a valid strict bound for
this orbit; only its replacement by `1` is invalid. -/
theorem corrected_error_bound_on_actual_closed_orbit :
    Real.log 2 / Real.log 3 - (2 : ℝ) / 4 <
      14 / ((2 : ℝ) * 4 * (3 : ℝ) ^ 2 * Real.log 3) := by
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  refine lt_of_mul_lt_mul_right (a := Real.log 3) ?_ h3pos.le
  have hleft :
      (Real.log 2 / Real.log 3 - (2 : ℝ) / 4) * Real.log 3 =
        Real.log 2 - (2 : ℝ) / 4 * Real.log 3 := by
    field_simp
  have hright :
      (14 / ((2 : ℝ) * 4 * (3 : ℝ) ^ 2 * Real.log 3)) * Real.log 3 =
        (14 : ℝ) / 72 := by
    field_simp
    norm_num
  rw [hleft, hright]
  norm_num
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

/-- The numerator-one estimate remains false when the base point is required
to be the minimum of its positive closed orbit. -/
theorem numerator_one_error_bound_false_on_minimal_closed_orbit :
    ¬ (Real.log 2 / Real.log 3 - (4 : ℝ) / 8 <
      1 / ((1 : ℝ) * 8 * Real.log 3)) := by
  have h := numerator_one_error_bound_false_on_actual_closed_orbit
  norm_num at h ⊢
  exact h



/-! ## Source component: `Thresholds.lean` -/


/-!
# Exact Legendre thresholds and a threshold countermodel

The main algebra is independent of Collatz: the correction-dependent error
bound yields the Legendre right-hand side under `2*k*C < n*3^S*log 3`.
The final examples are abstract Diophantine correction data, not an assertion
that a new Collatz cycle exists.
-/



/-- Cross-multiplied sufficient condition for the correction-dependent error
bound to imply Legendre's hypothesis. The absolute value is discharged by the
separate strict sign hypothesis. -/
theorem legendre_of_correction_error_of_exact_threshold
    {θ : ℝ} {k S n C : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hpos : 0 < θ - (S : ℝ) / k)
    (herror : θ - (S : ℝ) / k <
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3))
    (hthreshold : 2 * (k : ℝ) * C < (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    |θ - (S : ℝ) / k| < 1 / (2 * (k : ℝ) ^ 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hden : (0 : ℝ) < (n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3 := by
    positivity
  have hcorrected :
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3) <
        1 / (2 * (k : ℝ) ^ 2) := by
    apply (div_lt_div_iff₀ hden (by positivity)).2
    have hmul := mul_lt_mul_of_pos_right hthreshold hkR
    nlinarith [hmul]
  rw [abs_of_pos hpos]
  exact herror.trans hcorrected

/-- Since the correction error estimate itself is strict, it is enough for the
correction upper bound to be **at most** the Legendre right-hand side. This is
the exact non-strict cross-multiplied condition for that comparison. -/
theorem legendre_of_correction_error_of_threshold_le
    {θ : ℝ} {k S n C : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hpos : 0 < θ - (S : ℝ) / k)
    (herror : θ - (S : ℝ) / k <
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3))
    (hthreshold : 2 * (k : ℝ) * C ≤ (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    |θ - (S : ℝ) / k| < 1 / (2 * (k : ℝ) ^ 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hden : (0 : ℝ) < (n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3 := by
    positivity
  have hcorrected :
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3) ≤
        1 / (2 * (k : ℝ) ^ 2) := by
    apply (div_le_div_iff₀ hden (by positivity)).2
    have hmul := mul_le_mul_of_nonneg_right hthreshold hkR.le
    nlinarith [hmul]
  rw [abs_of_pos hpos]
  exact herror.trans_le hcorrected

/-- On an exact cycle equation, `C = n * (2^k - 3^S)`. Thus the height `n`
cancels from the non-strict Legendre comparison threshold. -/
theorem correction_threshold_le_of_cycle_equation
    {k S n C : ℕ} (hn : 0 < n)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + (C : ℤ))
    (hpower : 2 * (k : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) ≤
      (3 : ℝ) ^ S * Real.log 3) :
    2 * (k : ℝ) * C ≤ (n : ℝ) * (3 : ℝ) ^ S * Real.log 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) =
      (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hCeq : (C : ℝ) = (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) := by
    nlinarith [hcycleR]
  rw [hCeq]
  have hmul := mul_le_mul_of_nonneg_left hpower hnR.le
  nlinarith [hmul]

/-- Power-only sufficient condition for Legendre, using the exact cycle
equation and the correction-dependent error estimate. No height threshold or
`C ≤ 3^S` hypothesis is needed. -/
theorem legendre_of_correction_error_of_cycle_power_threshold
    {θ : ℝ} {k S n C : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hpos : 0 < θ - (S : ℝ) / k)
    (herror : θ - (S : ℝ) / k <
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3))
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + (C : ℤ))
    (hpower : 2 * (k : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) ≤
      (3 : ℝ) ^ S * Real.log 3) :
    |θ - (S : ℝ) / k| < 1 / (2 * (k : ℝ) ^ 2) := by
  exact legendre_of_correction_error_of_threshold_le hk hn hpos herror
    (correction_threshold_le_of_cycle_equation hn hcycle hpower)

/-- The simpler `n > 2*k/log 3` threshold is available after an independent
proof of `C ≤ 3^S`, not from the Level 3 sharp bound alone. -/
theorem exact_threshold_of_correction_le_three_pow
    {k S n C : ℕ} (hk : 0 < k)
    (hC : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hthreshold : 2 * (k : ℝ) < (n : ℝ) * Real.log 3) :
    2 * (k : ℝ) * C < (n : ℝ) * (3 : ℝ) ^ S * Real.log 3 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmul := mul_le_mul_of_nonneg_left hC (show (0 : ℝ) ≤ 2 * k by positivity)
  have hmul' := mul_lt_mul_of_pos_right hthreshold
    (show (0 : ℝ) < (3 : ℝ) ^ S by positivity)
  nlinarith [hmul, hmul']

/-- Abstract data satisfying the exact integer equation, the sharp Level 3
correction inequality, the power-gap sign, and the proposed C-free threshold.
This is a countermodel to the inference, not a claimed Collatz orbit. -/
theorem abstract_threshold_countermodel_data :
    (2 : ℤ) ^ 5 * (12 : ℤ) = (3 : ℤ) ^ 3 * (12 : ℤ) + (60 : ℤ) ∧
    60 + 2 ^ 5 ≤ 3 ^ 3 * 2 ^ (5 - 3) ∧ (3 : ℕ) ^ 3 < 2 ^ 5 ∧
    2 * (5 : ℝ) < 12 * Real.log 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  linarith [Real.log_three_gt_d9]

/-- The same abstract model satisfies the correct correction-factor error
bound. -/
theorem abstract_threshold_countermodel_correct_error :
    Real.log 2 / Real.log 3 - (3 : ℝ) / 5 <
      60 / ((12 : ℝ) * 5 * (3 : ℝ) ^ 3 * Real.log 3) := by
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  refine lt_of_mul_lt_mul_right (a := Real.log 3) ?_ h3pos.le
  have hleft :
      (Real.log 2 / Real.log 3 - (3 : ℝ) / 5) * Real.log 3 =
        Real.log 2 - (3 : ℝ) / 5 * Real.log 3 := by
    field_simp
  have hright :
      (60 / ((12 : ℝ) * 5 * (3 : ℝ) ^ 3 * Real.log 3)) * Real.log 3 =
        (1 : ℝ) / 27 := by
    field_simp
    norm_num
  rw [hleft, hright]
  norm_num
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

/-- Despite the proposed `n > 2*k/log 3` threshold, the actual error in this
model fails Legendre's required inequality. -/
theorem abstract_threshold_countermodel_legendre_fails :
    ¬ (|Real.log 2 / Real.log 3 - (3 : ℝ) / 5| <
      1 / (2 * (5 : ℝ) ^ 2)) := by
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have htheta : (3 : ℝ) / 5 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ h3pos).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [abs_of_pos (sub_pos.mpr htheta)]
  intro h
  have hmul := mul_lt_mul_of_pos_right h h3pos
  have hleft :
      (Real.log 2 / Real.log 3 - (3 : ℝ) / 5) * Real.log 3 =
        Real.log 2 - (3 : ℝ) / 5 * Real.log 3 := by
    field_simp
  rw [hleft] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]



/-! ## Source component: `ConvergentAudit.lean` -/


/-!
# Convergent-list API audit

These are exact numerical checks for `θ = log 2 / log 3`. They show that three
of the requested convergents cannot themselves be certified by the converse
Legendre theorem: its sufficient inequality is false there. Direct evaluation
of `GenContFract.of` is therefore required for the list.
-/



private theorem log_three_pos_audit : 0 < Real.log 3 := by
  linarith [Real.log_three_gt_d9]

/-- `0/1` is an initial convergent, but fails the sufficient Legendre test. -/
theorem zero_initial_convergent_fails_legendre_test :
    ¬ (|Real.log 2 / Real.log 3 - (0 : ℝ) / 1| <
      1 / (2 * (1 : ℝ) ^ 2)) := by
  have hθ : (1 : ℝ) / 2 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ log_three_pos_audit).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  norm_num
  rw [abs_of_pos (by linarith [hθ])]
  exact hθ.le

/-- `1/2` is a convergent, but its error is strictly larger than `1/8`. -/
theorem one_half_convergent_fails_legendre_test :
    ¬ (|Real.log 2 / Real.log 3 - (1 : ℝ) / 2| <
      1 / (2 * (2 : ℝ) ^ 2)) := by
  have hθ : (1 : ℝ) / 2 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ log_three_pos_audit).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [abs_of_pos (sub_pos.mpr hθ)]
  intro h
  have hmul := mul_lt_mul_of_pos_right h log_three_pos_audit
  have hleft :
      (Real.log 2 / Real.log 3 - (1 : ℝ) / 2) * Real.log 3 =
        Real.log 2 - (1 : ℝ) / 2 * Real.log 3 := by
    field_simp
  rw [hleft] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- `41/65` is a convergent, but fails the sufficient Legendre test too. -/
theorem forty_one_over_sixty_five_fails_legendre_test :
    ¬ (|Real.log 2 / Real.log 3 - (41 : ℝ) / 65| <
      1 / (2 * (65 : ℝ) ^ 2)) := by
  have hθ : (41 : ℝ) / 65 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ log_three_pos_audit).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [abs_of_pos (sub_pos.mpr hθ)]
  intro h
  have hmul := mul_lt_mul_of_pos_right h log_three_pos_audit
  have hleft :
      (Real.log 2 / Real.log 3 - (41 : ℝ) / 65) * Real.log 3 =
        Real.log 2 - (41 : ℝ) / 65 * Real.log 3 := by
    field_simp
  rw [hleft] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]



/-! ## Source component: `CandidateAudit.lean` -/


/-!
# Exact arithmetic audit of the requested convergent candidates

Above-ratio candidates contradict the positive cycle equation directly. For
below-ratio candidates, `PowerLegendreCondition` is the sufficient condition
proved in `Thresholds.lean`; this file certifies its numerical status without
asserting any cycle existence or full cycle exclusion.
-/


set_option exponentiation.threshold 60000

/-- The power gap sign forced by a nonnegative correction. -/
theorem threePow_le_twoPow_of_cycle_equation {k S n : ℕ} {C : ℤ}
    (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    3 ^ S ≤ 2 ^ k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCR : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) =
      (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hle : (3 : ℝ) ^ S ≤ (2 : ℝ) ^ k := by
    apply le_of_mul_le_mul_right _ hnR
    rw [hcycleR]
    exact le_add_of_nonneg_right hCR
  exact_mod_cast hle

/-- Sufficient power-only comparison used for the correction/Legendre bound. -/
def PowerLegendreCondition (k S : ℕ) : Prop :=
  2 * (k : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) ≤ (3 : ℝ) ^ S * Real.log 3

/-- The above-ratio convergents have the opposite strict power inequality. -/
theorem above_candidates_power_opposite :
    2 ^ 1 < 3 ^ 1 ∧ 2 ^ 3 < 3 ^ 2 ∧ 2 ^ 19 < 3 ^ 12 ∧
      2 ^ 84 < 3 ^ 53 ∧ 2 ^ 1054 < 3 ^ 665 := by
  decide

/-- No positive cycle equation has `(S,k)=(1,1)`. -/
theorem no_cycle_equation_one_one {n : ℕ} {C : ℤ} (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ 1 * (n : ℤ) = (3 : ℤ) ^ 1 * (n : ℤ) + C) : False := by
  have hle := threePow_le_twoPow_of_cycle_equation hn hC hcycle
  have hopp : 2 ^ 1 < 3 ^ 1 := by decide
  exact (not_le_of_gt hopp) hle

/-- No positive cycle equation has `(S,k)=(665,1054)`. -/
theorem no_cycle_equation_665_1054 {n : ℕ} {C : ℤ} (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ 1054 * (n : ℤ) = (3 : ℤ) ^ 665 * (n : ℤ) + C) : False := by
  have hle := threePow_le_twoPow_of_cycle_equation hn hC hcycle
  have hopp : 2 ^ 1054 < 3 ^ 665 := by decide
  exact (not_le_of_gt hopp) hle

/-- The power-only Legendre comparison succeeds at `5/8`. -/
theorem powerLegendre_5_8 : PowerLegendreCondition 8 5 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_gt_d9]

/-- The power-only Legendre comparison succeeds at `306/485`. -/
theorem powerLegendre_306_485 : PowerLegendreCondition 485 306 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_gt_d9]

/-- The power-only Legendre comparison succeeds at `15601/24727`. -/
theorem powerLegendre_15601_24727 : PowerLegendreCondition 24727 15601 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_gt_d9]

/-- The same sufficient comparison fails at `0/1`. -/
theorem not_powerLegendre_0_1 : ¬ PowerLegendreCondition 1 0 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_lt_d9]

/-- The same sufficient comparison fails at `1/2`. -/
theorem not_powerLegendre_1_2 : ¬ PowerLegendreCondition 2 1 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_lt_d9]

/-- The same sufficient comparison fails at `41/65`. This candidate needs a
separate argument; it cannot be covered by the power-only Legendre test. -/
theorem not_powerLegendre_41_65 : ¬ PowerLegendreCondition 65 41 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_lt_d9]
end CollatzL6IndependentAudit

namespace CollatzContinuedFractions

/-- The real threshold `log 2 / log 3`. -/
noncomputable abbrev thetaCrit : ℝ := CollatzLevel6Integration.logTwoOverLogThree

/-- The logarithmic gap of a cycle candidate. -/
noncomputable abbrev cycleLogGap (k S : ℕ) : ℝ := CollatzLevel6Integration.cycleLogGap k S

/-- The rational slope `S / k`. -/
abbrev rationalSlope (S k : ℕ) : ℚ := CollatzLevel6Integration.rationalSlope S k

/-- The common accelerated map. -/
abbrev acceleratedStep (n : ℕ) : ℕ := CollatzLevel6BitBalance.acceleratedStep n

/-- The common accelerated orbit. -/
abbrev acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ :=
  CollatzLevel6BitBalance.acceleratedOrbit n m

/-- Odd-step count of a finite accelerated prefix. -/
abbrev cycleOdds (n : ℕ) (k : ℕ) : ℕ := CollatzLevel6BitBalance.cycleOdds n k

/-- Every odd prefix step overflows its next binary threshold. -/
abbrev AllOddOverflow (n : ℕ) (k : ℕ) : Prop :=
  CollatzLevel6BitBalance.AllOddOverflow n k

/-- No odd prefix step overflows its next binary threshold. -/
abbrev NoOddOverflow (n : ℕ) (k : ℕ) : Prop :=
  CollatzLevel6BitBalance.NoOddOverflow n k

/-- [P] Exact block balance with the nonoverflow count exposed. -/
theorem size_orbit_balance {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k + CollatzLevel6BitBalance.oddNonoverflows n k =
      Nat.size n + 2 * cycleOdds n k :=
  CollatzLevel6BitBalance.size_orbit_balance hn k

/-- [P] Non-truncated block upper bound. -/
theorem size_orbit_add_k_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k :=
  CollatzLevel6BitBalance.size_orbit_add_k_le hn k

/-- [P] Equality in the block bound is exactly all-odd-overflow. -/
theorem size_orbit_add_k_eq_iff_allOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + 2 * cycleOdds n k ↔
      AllOddOverflow n k :=
  CollatzLevel6BitBalance.size_orbit_add_k_eq_iff_allOddOverflow hn k

/-- [P] Exact no-odd-overflow block formula. -/
theorem size_orbit_add_k_eq_of_noOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ)
    (hnonoverflow : NoOddOverflow n k) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + cycleOdds n k :=
  CollatzLevel6BitBalance.size_orbit_add_k_eq_of_noOddOverflow hn k hnonoverflow

/-- [P] The installed Legendre theorem, used with its exact denominator. -/
theorem legendre_of_exact_hypothesis {ξ : ℝ} {q : ℚ}
    (h : |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2)) :
    ∃ j, (GenContFract.of ξ).convs j = (q : ℝ) :=
  Real.exists_convs_eq_rat h

/-- [P] Certified partial quotients of `log 2 / log 3`. -/
theorem cfPrefix_logRatio : CollatzLevel6.CFPrefix thetaCrit CollatzLevel6.logPrefix :=
  CollatzLevel6.cfPrefix_logRatio

/-- [P] All requested convergents, evaluated directly in Mathlib. -/
theorem convs_logRatio_0 :
    (GenContFract.of thetaCrit).convs 0 = ((0 / 1 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_0

theorem convs_logRatio_1 :
    (GenContFract.of thetaCrit).convs 1 = ((1 / 1 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_1

theorem convs_logRatio_2 :
    (GenContFract.of thetaCrit).convs 2 = ((1 / 2 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_2

theorem convs_logRatio_3 :
    (GenContFract.of thetaCrit).convs 3 = ((2 / 3 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_3

theorem convs_logRatio_4 :
    (GenContFract.of thetaCrit).convs 4 = ((5 / 8 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_4

theorem convs_logRatio_5 :
    (GenContFract.of thetaCrit).convs 5 = ((12 / 19 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_5

theorem convs_logRatio_6 :
    (GenContFract.of thetaCrit).convs 6 = ((41 / 65 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_6

theorem convs_logRatio_7 :
    (GenContFract.of thetaCrit).convs 7 = ((53 / 84 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_7

theorem convs_logRatio_8 :
    (GenContFract.of thetaCrit).convs 8 = ((306 / 485 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_8

theorem convs_logRatio_9 :
    (GenContFract.of thetaCrit).convs 9 = ((665 / 1054 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_9

theorem convs_logRatio_10 :
    (GenContFract.of thetaCrit).convs 10 = ((15601 / 24727 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_10

/-- [P] From a strict power inequality, the slope is below the threshold. -/
theorem slope_lt_logRatio_of_power_lt {k S : ℕ} (hk : 0 < k)
    (hpow : (3 : ℝ) ^ S < (2 : ℝ) ^ k) :
    ((rationalSlope S k : ℚ) : ℝ) < thetaCrit :=
  CollatzLevel6Integration.slope_lt_logRatio_of_power_lt hk hpow

/-- [P] The exact correction-dependent cycle error bound. -/
theorem cycle_logRatio_error_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    |thetaCrit - ((rationalSlope S k : ℚ) : ℝ)| <
      (C : ℝ) / (((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3)) :=
  CollatzLevel6Integration.cycle_logRatio_error_int hk hn hC hcycle

/-- [P] General correction-dependent convergent reduction. -/
theorem cycle_exists_convs_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hthreshold : 2 * (k : ℝ) * (C : ℝ) <
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    ∃ j, (GenContFract.of thetaCrit).convs j = ((rationalSlope S k : ℚ) : ℝ) :=
  CollatzLevel6Integration.cycle_exists_convs_int hk hn hC hcycle hthreshold

/-- [C] Numerator-one convergent reduction, conditional on `C ≤ 3^S`. -/
theorem cycle_exists_convs_of_correction_le {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hsmall : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hnlarge : 2 * (k : ℝ) / Real.log 3 < (n : ℝ)) :
    ∃ j, (GenContFract.of thetaCrit).convs j = ((rationalSlope S k : ℚ) : ℝ) :=
  CollatzLevel6Integration.cycle_exists_convs_of_correction_le
    hk hn hC hcycle hsmall hnlarge

/-- [P] The sharp closed-orbit correction bound yields `n ≤ 150` for
periods at most twelve. -/
theorem cycle_le_150_of_period_le_12 {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hk12 : k ≤ 12) (hcycle : CollatzDiophantineRigidity.acceleratedOrbit n k = n) : n ≤ 150 :=
  CollatzLevel6SmallPeriod.cycle_le_150_of_period_le_12 hn hk hk12 hcycle

/-- [P] No value at least three has an accelerated return time at most twelve. -/
theorem no_cycle_of_three_le_of_period_le_12 {n k : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hk12 : k ≤ 12) : CollatzDiophantineRigidity.acceleratedOrbit n k ≠ n :=
  CollatzLevel6SmallPeriod.no_cycle_of_three_le_of_period_le_12 hn hk hk12

/-- [P] Every positive point with return time at most twelve is trivial. -/
theorem eq_one_or_two_of_cycle_of_period_le_12 {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hk12 : k ≤ 12)
    (hcycle : CollatzDiophantineRigidity.acceleratedOrbit n k = n) : n = 1 ∨ n = 2 :=
  CollatzLevel6SmallPeriod.eq_one_or_two_of_cycle_of_period_le_12 hn hk hk12 hcycle

/-- [P] The retained `2^k/Λ` term strengthens the original sharp ratio. -/
theorem cycle_add_two_pow_div_gap_le_original_ratio {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcycle : CollatzDiophantineRigidity.acceleratedOrbit n k = n)
    (hS : 0 < CollatzDiophantineRigidity.cycleOdds n k) :
    (n : ℝ) + (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 3 ^ CollatzDiophantineRigidity.cycleOdds n k) ≤
      ((3 ^ CollatzDiophantineRigidity.cycleOdds n k * 2 ^ (k - CollatzDiophantineRigidity.cycleOdds n k) : ℕ) : ℝ) /
        ((2 : ℝ) ^ k - 3 ^ CollatzDiophantineRigidity.cycleOdds n k) :=
  CollatzDiophantineRigidity.cycle_add_two_pow_div_gap_le_original_ratio hn hk hcycle hS

/-- [P] Equality in the conventional correction bound is exactly odd-suffix. -/
theorem correction_bound_eq_iff_oddSuffix (ω : ℕ → Bool) (k : ℕ) :
    CollatzLevel6Correction.correction ω k + 2 ^ k =
        3 ^ CollatzLevel6Correction.oddCount ω k * 2 ^ (k - CollatzLevel6Correction.oddCount ω k) ↔
      CollatzLevel6Correction.OddSuffix ω k :=
  CollatzLevel6Correction.correction_bound_eq_iff_oddSuffix ω k

/-- [P] Power-only sufficient condition for a convergent, after cancelling
the height in the exact cycle equation. -/
theorem cycle_exists_convs_of_power_threshold {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n)
    (hpos : 0 < thetaCrit - (S : ℝ) / k)
    (herror : thetaCrit - (S : ℝ) / k <
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3))
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hpower : 2 * (k : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) ≤ (3 : ℝ) ^ S * Real.log 3) :
    ∃ j, (GenContFract.of thetaCrit).convs j = (((S : ℚ) / (k : ℚ)) : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3 := by
    have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hCR : (0 : ℝ) < C :=
    (div_pos_iff_of_pos_right hden).mp (hpos.trans herror)
  have hC : 0 ≤ C := by exact_mod_cast hCR.le
  lift C to ℕ using hC
  apply CollatzLevel6.exists_convs_eq_natCast_div S k hk
  exact CollatzL6IndependentAudit.legendre_of_correction_error_of_cycle_power_threshold
    hk hn hpos herror hcycle hpower

/-- [H] New Level 6 input containing only finite-prefix rigidity. -/
abbrev Level6_DiophantineContinuedFractionInput : Prop :=
  CollatzLevel78Architecture.Level6_DiophantineContinuedFractionInput

/-- [H] Penultimate convergent bridge at an explicit height cutoff. -/
abbrev Level7_PenultimateBakerConvergentBridge (H : ℕ) : Prop :=
  CollatzLevel78Architecture.Level7_PenultimateBakerConvergentBridge H

/-- The final positive Collatz statement, not asserted without its inputs. -/
abbrev Level8_CompleteCollatzConjecture : Prop :=
  CollatzLevel78Architecture.Level8_CompleteCollatzConjecture

/-- [C] Conditional Level 6 + Level 7 implies Level 8. -/
theorem level6_and_level7_implies_level8 {H : ℕ}
    (h6 : Level6_DiophantineContinuedFractionInput)
    (h7 : Level7_PenultimateBakerConvergentBridge H) :
    Level8_CompleteCollatzConjecture :=
  CollatzLevel78Architecture.level6_and_level7_implies_level8 h6 h7

end CollatzContinuedFractions

/-!
# Level 7: an audited penultimate bridge

This autonomous module separates proved arithmetic [P], conditional closures
[C], and open interfaces [H].  It makes no unconditional Collatz claim.

Two statement boundaries are explicit: the correction/Baker lower bounds need
an additional actual-cycle comparison for cycle exclusion, and the requested
Carry principle is equivalent to Level 8, even when restricted to its
`Nat.size`-only alternative. The two-field closure is proved via Carry;
`EffectiveBakerLogLinearBound` and `smallPeriod19_fin_certificate` belong to
the separate finite/diophantine nontrivial-cycle exclusion branch.
-/



namespace CollatzPenultimateBit
/-!
# Exact block bit-length balance for accelerated Collatz steps

For a positive starting value, let `S` be the number of odd steps and let `N`
count the odd steps at which `3*x+1` does **not** reach the next binary
threshold.  The exact invariant proved below is

  `size (orbit n k) + k + N = size n + 2*S`.

There is no subtraction in any statement.  The familiar upper bound, its
all-odd-overflow equality case, and the no-odd-overflow formula are immediate
corollaries.  Nothing here asserts convergence or excludes a Collatz cycle.
-/


/-- The Terras accelerated map, exactly as in Levels 3 and 5. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Number of odd steps before time `k`; this recursion matches Level 3. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

/-- An odd step whose output does not cross the next binary threshold. -/
def IsOddNonoverflow (x : ℕ) : Prop :=
  x % 2 = 1 ∧ 3 * x + 1 < 2 ^ (Nat.size x + 1)

instance isOddNonoverflowDecidable (x : ℕ) : Decidable (IsOddNonoverflow x) := by
  unfold IsOddNonoverflow
  infer_instance

/-- Number of odd nonoverflow steps before time `k`. -/
def oddNonoverflows (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddNonoverflows n k + if IsOddNonoverflow (acceleratedOrbit n k) then 1 else 0

@[simp] theorem oddNonoverflows_zero (n : ℕ) : oddNonoverflows n 0 = 0 := rfl

/-- Every odd step in the prefix crosses the next binary threshold. -/
def AllOddOverflow (n : ℕ) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → acceleratedOrbit n j % 2 = 1 →
    2 ^ (Nat.size (acceleratedOrbit n j) + 1) ≤ 3 * acceleratedOrbit n j + 1

/-- No odd step in the prefix crosses the next binary threshold. -/
def NoOddOverflow (n : ℕ) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → acceleratedOrbit n j % 2 = 1 →
    3 * acceleratedOrbit n j + 1 < 2 ^ (Nat.size (acceleratedOrbit n j) + 1)

/-! ## Positivity and exact one-step size equations -/

theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h <;> omega

theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

theorem two_mul_acceleratedStep_of_even {n : ℕ} (hn : n % 2 = 0) :
    2 * acceleratedStep n = n := by
  unfold acceleratedStep
  rw [if_pos hn]
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  have h := Nat.div_mul_cancel hdiv
  omega

theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    2 * acceleratedStep n = 3 * n + 1 := by
  unfold acceleratedStep
  rw [if_neg (by omega)]
  have hdiv : 2 ∣ 3 * n + 1 := by omega
  have h := Nat.div_mul_cancel hdiv
  omega

/-- Positive halving decreases size by one, expressed only with addition. -/
theorem size_acceleratedStep_add_one_of_even_pos {n : ℕ} (hn : 0 < n)
    (heven : n % 2 = 0) :
    Nat.size (acceleratedStep n) + 1 = Nat.size n := by
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
  have htwo : 2 ≤ n := by omega
  have hqpos : 0 < n / 2 := Nat.div_pos htwo (by norm_num)
  have hmul : n / 2 * 2 = n := Nat.div_mul_cancel hdiv
  have hsize : Nat.size n = Nat.size (n / 2) + 1 := by
    calc
      Nat.size n = Nat.size (n / 2 * 2) := congrArg Nat.size hmul.symm
      _ = Nat.size (n / 2) + 1 := by
        simpa [Nat.shiftLeft_eq_mul_pow] using
          (Nat.size_shiftLeft (m := n / 2) (Nat.ne_of_gt hqpos) 1)
  have hstep : acceleratedStep n = n / 2 := by simp [acceleratedStep, heven]
  rw [hstep, hsize]

/-- An odd accelerated step strictly increases its input. -/
theorem lt_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    n < acceleratedStep n := by
  have hdouble := two_mul_acceleratedStep_of_odd hn
  omega

/-- The size after an odd step lies between `L` and `L+1`. -/
theorem size_acceleratedStep_bounds_of_odd_pos {n : ℕ} (_hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size n ≤ Nat.size (acceleratedStep n) ∧
      Nat.size (acceleratedStep n) ≤ Nat.size n + 1 := by
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hgrow := lt_acceleratedStep_of_odd hodd
  have hlower : Nat.size n ≤ Nat.size (acceleratedStep n) :=
    Nat.size_le_size (Nat.le_of_lt hgrow)
  have hnlt : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have hpow : 2 * 2 ^ (Nat.size n + 1) = 4 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hupperlt : acceleratedStep n < 2 ^ (Nat.size n + 1) := by
    omega
  exact ⟨hlower, Nat.size_le.mpr hupperlt⟩

/-- Overflow is exactly the size-increasing odd alternative. -/
theorem size_acceleratedStep_of_odd_overflow {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) (hoverflow : 2 ^ (Nat.size n + 1) ≤ 3 * n + 1) :
    Nat.size (acceleratedStep n) = Nat.size n + 1 := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hle : 2 ^ Nat.size n ≤ acceleratedStep n := by omega
  have hlt : Nat.size n < Nat.size (acceleratedStep n) := Nat.lt_size.mpr hle
  omega

/-- Nonoverflow is exactly the size-preserving odd alternative. -/
theorem size_acceleratedStep_of_odd_nonoverflow {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) (hnonoverflow : 3 * n + 1 < 2 ^ (Nat.size n + 1)) :
    Nat.size (acceleratedStep n) = Nat.size n := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hlt : acceleratedStep n < 2 ^ Nat.size n := by omega
  have hle : Nat.size (acceleratedStep n) ≤ Nat.size n := Nat.size_le.mpr hlt
  omega

/-! ## Prefix recurrences -/

theorem cycleOdds_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  simp [cycleOdds, h]

theorem cycleOdds_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 1) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]

theorem oddNonoverflows_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    oddNonoverflows n (k + 1) = oddNonoverflows n k := by
  have hnot : ¬ IsOddNonoverflow (acceleratedOrbit n k) := by
    rintro ⟨hodd, _⟩
    omega
  simp [oddNonoverflows, hnot]

theorem oddNonoverflows_succ_of_overflow {n k : ℕ}
    (hodd : acceleratedOrbit n k % 2 = 1)
    (hoverflow : 2 ^ (Nat.size (acceleratedOrbit n k) + 1) ≤
      3 * acceleratedOrbit n k + 1) :
    oddNonoverflows n (k + 1) = oddNonoverflows n k := by
  have hnot : ¬ IsOddNonoverflow (acceleratedOrbit n k) := by
    rintro ⟨_, hnonoverflow⟩
    omega
  simp [oddNonoverflows, hnot]

theorem oddNonoverflows_succ_of_nonoverflow {n k : ℕ}
    (hodd : acceleratedOrbit n k % 2 = 1)
    (hnonoverflow : 3 * acceleratedOrbit n k + 1 <
      2 ^ (Nat.size (acceleratedOrbit n k) + 1)) :
    oddNonoverflows n (k + 1) = oddNonoverflows n k + 1 := by
  have h : IsOddNonoverflow (acceleratedOrbit n k) := ⟨hodd, hnonoverflow⟩
  simp [oddNonoverflows, h]

/-! ## The exact block invariant and its consequences -/

/-- Exact block balance.  Each even step is tight, each odd overflow adds one
more bit than the odd-step allowance, and each odd nonoverflow leaves one unit
of deficit `N`. -/
theorem size_orbit_balance {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k + oddNonoverflows n k =
      Nat.size n + 2 * cycleOdds n k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkpos : 0 < acceleratedOrbit n k := acceleratedOrbit_pos hn k
      by_cases heven : acceleratedOrbit n k % 2 = 0
      · have hsize := size_acceleratedStep_add_one_of_even_pos hkpos heven
        rw [acceleratedOrbit_succ, cycleOdds_succ_of_even heven,
          oddNonoverflows_succ_of_even heven]
        omega
      · have hodd : acceleratedOrbit n k % 2 = 1 := by omega
        by_cases hoverflow : 2 ^ (Nat.size (acceleratedOrbit n k) + 1) ≤
            3 * acceleratedOrbit n k + 1
        · have hsize := size_acceleratedStep_of_odd_overflow hkpos hodd hoverflow
          rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd hodd,
            oddNonoverflows_succ_of_overflow hodd hoverflow]
          omega
        · have hnonoverflow : 3 * acceleratedOrbit n k + 1 <
              2 ^ (Nat.size (acceleratedOrbit n k) + 1) := by omega
          have hsize := size_acceleratedStep_of_odd_nonoverflow hkpos hodd hnonoverflow
          rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd hodd,
            oddNonoverflows_succ_of_nonoverflow hodd hnonoverflow]
          omega

/-- The requested non-truncated block upper bound. -/
theorem size_orbit_add_k_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k := by
  have h := size_orbit_balance hn k
  omega

/-- The nonoverflow count vanishes exactly when every odd prefix step overflows. -/
theorem oddNonoverflows_eq_zero_iff_allOddOverflow (n : ℕ) (k : ℕ) :
    oddNonoverflows n k = 0 ↔ AllOddOverflow n k := by
  induction k with
  | zero =>
      constructor
      · intro _ j hj
        exact (Nat.not_lt_zero j hj).elim
      · intro _
        rfl
  | succ k ih =>
      constructor
      · intro hzero
        have hprefixZero : oddNonoverflows n k = 0 := by
          simp only [oddNonoverflows] at hzero
          omega
        have hprefix : AllOddOverflow n k := ih.mp hprefixZero
        intro j hj hodd
        by_cases hjk : j = k
        · subst j
          by_contra hnot
          have hnonoverflow : 3 * acceleratedOrbit n k + 1 <
              2 ^ (Nat.size (acceleratedOrbit n k) + 1) := by omega
          have hnon : IsOddNonoverflow (acceleratedOrbit n k) := ⟨hodd, hnonoverflow⟩
          simp [oddNonoverflows, hnon] at hzero
        · exact hprefix j (by omega) hodd
      · intro hall
        have hprefix : AllOddOverflow n k := by
          intro j hj
          exact hall j (by omega)
        have hprefixZero : oddNonoverflows n k = 0 := ih.mpr hprefix
        have hnot : ¬ IsOddNonoverflow (acceleratedOrbit n k) := by
          rintro ⟨hodd, hnonoverflow⟩
          have hoverflow := hall k (by omega) hodd
          omega
        simp [oddNonoverflows, hnot, hprefixZero]

/-- Equality in the block bound holds exactly when every odd step overflows. -/
theorem size_orbit_add_k_eq_iff_allOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + 2 * cycleOdds n k ↔
      AllOddOverflow n k := by
  rw [← oddNonoverflows_eq_zero_iff_allOddOverflow]
  have h := size_orbit_balance hn k
  omega

/-- Equality in the block bound under the explicit overflow hypothesis. -/
theorem size_orbit_add_k_eq_of_allOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ)
    (hoverflow : AllOddOverflow n k) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + 2 * cycleOdds n k :=
  (size_orbit_add_k_eq_iff_allOddOverflow hn k).mpr hoverflow

/-- With no odd overflow, every odd step contributes exactly one to the
nonoverflow count. -/
theorem oddNonoverflows_eq_cycleOdds_of_noOddOverflow (n : ℕ) (k : ℕ)
    (hnonoverflow : NoOddOverflow n k) :
    oddNonoverflows n k = cycleOdds n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hprefix : NoOddOverflow n k := by
        intro j hj
        exact hnonoverflow j (by omega)
      have hlast := hnonoverflow k (by omega)
      by_cases heven : acceleratedOrbit n k % 2 = 0
      · rw [oddNonoverflows_succ_of_even heven, cycleOdds_succ_of_even heven]
        exact ih hprefix
      · have hodd : acceleratedOrbit n k % 2 = 1 := by omega
        have hno := hlast hodd
        rw [oddNonoverflows_succ_of_nonoverflow hodd hno,
          cycleOdds_succ_of_odd hodd, ih hprefix]

/-- Complementary exact formula when no odd step overflows. -/
theorem size_orbit_add_k_eq_of_noOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ)
    (hnonoverflow : NoOddOverflow n k) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + cycleOdds n k := by
  have h := size_orbit_balance hn k
  have hcount := oddNonoverflows_eq_cycleOdds_of_noOddOverflow n k hnonoverflow
  omega

/-! ## Concrete boundary and edge-case checks -/

theorem test_zero_time (n : ℕ) :
    Nat.size (acceleratedOrbit n 0) + 0 = Nat.size n + 2 * cycleOdds n 0 ∧
      oddNonoverflows n 0 = 0 ∧ AllOddOverflow n 0 ∧ NoOddOverflow n 0 := by
  refine ⟨by simp, rfl, ?_, ?_⟩
  · intro j hj
    exact (Nat.not_lt_zero j hj).elim
  · intro j hj
    exact (Nat.not_lt_zero j hj).elim

/-- Positivity is necessary: at zero the unguarded one-step block bound fails. -/
theorem test_zero_counterexample :
    ¬ (Nat.size (acceleratedOrbit 0 1) + 1 ≤ Nat.size 0 + 2 * cycleOdds 0 1) ∧
      ¬ (Nat.size (acceleratedOrbit 0 1) + 1 = Nat.size 0 + cycleOdds 0 1) := by
  decide

/-- At `n=1`, the first odd step is an equality-threshold overflow. -/
theorem test_one_allOddOverflow :
    AllOddOverflow 1 1 ∧
      Nat.size (acceleratedOrbit 1 1) + 1 = Nat.size 1 + 2 * cycleOdds 1 1 := by
  constructor
  · intro j hj hodd
    have hj0 : j = 0 := by omega
    subst j
    decide
  · decide

/-- At `n=9`, the first odd step is nonoverflow, and the block bound is strict. -/
theorem test_nine_noOddOverflow :
    NoOddOverflow 9 1 ∧
      Nat.size (acceleratedOrbit 9 1) + 1 = Nat.size 9 + cycleOdds 9 1 ∧
      Nat.size (acceleratedOrbit 9 1) + 1 < Nat.size 9 + 2 * cycleOdds 9 1 := by
  refine ⟨?_, by decide, by decide⟩
  intro j hj hodd
  have hj0 : j = 0 := by omega
  subst j
  decide

/-- A two-step no-overflow prefix includes a following even step. -/
theorem test_nine_two_steps :
    NoOddOverflow 9 2 ∧
      Nat.size (acceleratedOrbit 9 2) + 2 = Nat.size 9 + cycleOdds 9 2 := by
  refine ⟨?_, by decide⟩
  intro j hj hodd
  have hjcases : j = 0 ∨ j = 1 := by omega
  rcases hjcases with rfl | rfl
  · decide
  · have heven : acceleratedOrbit 9 1 % 2 = 0 := by decide
    omega
end CollatzPenultimateBit

namespace CollatzLevel7Carry
/-!
# Level 7 carry/bit-balance reductions

This module is autonomous and imports only `Mathlib`. It proves arithmetic
consequences of the Level 6 bit bound, and conditional dynamical consequences
of `CarryOverflowNonPersistence`. It does not construct either open input and
does not assert Collatz unconditionally.

The exact Level 6 balance, with `N` odd nonoverflows and `S` odd steps, is

  `size (orbit n k) + k + N = size n + 2 * S`.

Thus absence of a terminal size drop gives `k + N ≤ 2 * S`. Writing
`k = E + S` and `S = O + N`, where `E` counts even steps and `O` odd
overflows, this says precisely `E ≤ O`. It is a necessary prefix condition,
not by itself an eventual-descent theorem.
-/


open Function

/-- The Terras accelerated map, identical to the Level 3/5/6 definition. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Number of odd steps before time `k`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

/-- The non-truncated Level 6 block upper bound for one starting value. -/
def BlockBitBound (n : ℕ) : Prop :=
  ∀ k : ℕ, Nat.size (acceleratedOrbit n k) + k ≤
    Nat.size n + 2 * cycleOdds n k

/-- No nonempty prefix ends at a strictly smaller binary size. -/
def NoPositiveTimeSizeDecrease (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ¬ Nat.size (acceleratedOrbit n k) < Nat.size n

/-- Pure cancellation form of the requested bit-length deduction. -/
theorem size_lt_of_add_le_of_two_mul_lt {a b k S : ℕ}
    (hbound : a + k ≤ b + 2 * S) (hsparse : 2 * S < k) : a < b := by
  omega

/-- If `2*S < k`, the Level 6 block bound forces a strict size decrease.
No natural subtraction is used. -/
theorem size_orbit_lt_of_two_mul_odds_lt {n k : ℕ}
    (hbound : BlockBitBound n) (hsparse : 2 * cycleOdds n k < k) :
    Nat.size (acceleratedOrbit n k) < Nat.size n := by
  exact size_lt_of_add_le_of_two_mul_lt (hbound k) hsparse

/-- Contrapositive prefix consequence: if no positive-time prefix decreases
size, then `k ≤ 2*S_k` for every nonempty prefix. -/
theorem prefix_odds_lower_bound {n : ℕ}
    (hbound : BlockBitBound n) (hno : NoPositiveTimeSizeDecrease n)
    {k : ℕ} (hk : 0 < k) : k ≤ 2 * cycleOdds n k := by
  have hsize : Nat.size n ≤ Nat.size (acceleratedOrbit n k) :=
    Nat.le_of_not_gt (hno k hk)
  have h := hbound k
  omega

/-- The sharper consequence of the exact Level 6 balance retains the
nonoverflow count `N`. -/
theorem prefix_nonoverflow_balance {n k N : ℕ}
    (hbalance : Nat.size (acceleratedOrbit n k) + k + N =
      Nat.size n + 2 * cycleOdds n k)
    (hno : ¬ Nat.size (acceleratedOrbit n k) < Nat.size n) :
    k + N ≤ 2 * cycleOdds n k := by
  have hsize : Nat.size n ≤ Nat.size (acceleratedOrbit n k) :=
    Nat.le_of_not_gt hno
  omega

/-- Exact overflow-density wording. If `E` is the even-step count, `O` the
odd-overflow count, and `N` the odd-nonoverflow count, then no terminal size
drop implies `E ≤ O`. This is only a condition on the audited prefix. -/
theorem even_steps_le_odd_overflows_of_balance {n k E O N : ℕ}
    (hbalance : Nat.size (acceleratedOrbit n k) + k + N =
      Nat.size n + 2 * cycleOdds n k)
    (hk : k = E + cycleOdds n k) (hS : cycleOdds n k = O + N)
    (hno : ¬ Nat.size (acceleratedOrbit n k) < Nat.size n) : E ≤ O := by
  have hsize : Nat.size n ≤ Nat.size (acceleratedOrbit n k) :=
    Nat.le_of_not_gt hno
  omega

/-- A strictly smaller binary size implies a strictly smaller natural value. -/
theorem lt_of_size_lt_size {a b : ℕ} (h : Nat.size a < Nat.size b) : a < b := by
  by_contra hab
  have hba : b ≤ a := by omega
  exact (Nat.not_le_of_gt h) (Nat.size_le_size hba)

/-- [H] Requested carry/overflow non-persistence input. No inhabitant is
constructed in this module. Either alternative yields positive-time strict
descent, hence arrival at `1` by well-founded induction; conversely Level 8
supplies such a descent. Restricting the definition to the `Nat.size`
alternative alone still gives an equivalent formulation of
`Level8_CompleteCollatzConjecture`, not an independently weaker carry theorem. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
      acceleratedOrbit n k < n)

/-- A natural-valued deterministic orbit has one uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- Strict descent at a positive time, for every value greater than one. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- The forward orbit reaches one. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- The requested positive Level 8 conclusion. -/
def Level8_CompleteCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- Positive accelerated inputs remain positive. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

/-- Every accelerated iterate of a positive input is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  exact iterate_pos (fun _ h => acceleratedStep_pos h) hn k

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- The value two reaches one in one accelerated step. -/
theorem reachesOne_two : ReachesOne acceleratedStep 2 := by
  exact ⟨1, acceleratedStep_two⟩

/-- The value one reaches one at time zero. -/
theorem reachesOne_one : ReachesOne acceleratedStep 1 := ⟨0, rfl⟩

/-- The carry principle supplies large-value strict descent. Its size-drop
alternative is redundant after `lt_of_size_lt_size`. -/
theorem large_descent_of_carryOverflowNonPersistence
    (hcarry : CarryOverflowNonPersistence) :
    ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 0 < k ∧ acceleratedOrbit n k < n := by
  intro n hn
  obtain ⟨k, hk, hdrop⟩ := hcarry n hn
  refine ⟨k, by omega, ?_⟩
  rcases hdrop with hsize | hvalue
  · exact lt_of_size_lt_size hsize
  · exact hvalue

/-- Carry non-persistence implies full positive-time strict descent. The
missing `n = 2` case is discharged by the actual map; `n = 1` is outside the
strict-descent domain. -/
theorem strictDescent_of_carryOverflowNonPersistence
    (hcarry : CarryOverflowNonPersistence) : StrictDescent acceleratedStep := by
  intro n hn
  by_cases hn2 : n = 2
  · subst n
    exact ⟨1, by norm_num, by norm_num [Function.iterate_succ_apply', acceleratedStep]⟩
  · have hn3 : 3 ≤ n := by omega
    exact large_descent_of_carryOverflowNonPersistence hcarry n hn3

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- Reaching a bounded point bounds the whole orbit, including its prefix. -/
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

/-- The trivial-cycle tail based at one is bounded. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Well-founded positive-time descent gives boundedness. -/
theorem boundedOrbit_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1) (hdesc : StrictDescent T) :
    EveryPositiveOrbitBounded T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        rw [hdecomp, Function.iterate_add_apply]
        exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Conditional boundedness from carry non-persistence, for every positive
starting value. -/
theorem carryOverflowNonPersistence_bounded
    (hcarry : CarryOverflowNonPersistence) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded
    (strictDescent_of_carryOverflowNonPersistence hcarry)

/-- In fact, positive-time descent proves reaching one directly by strong
induction; boundedness and a separate cycle-exclusion input are unnecessary
for this implication. -/
theorem reachesOne_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n) (hdesc : StrictDescent T) :
    ∀ n : ℕ, 0 < n → ReachesOne T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      have hnlt : 1 < n := by omega
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨m, hm⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨m + k, ?_⟩
      rw [Function.iterate_add_apply]
      exact hm

/-- Conditional strengthening: the requested carry principle alone implies
the positive Level 8 conclusion. This theorem assumes `hcarry`; it is not an
unconditional Collatz proof. -/
theorem carryOverflowNonPersistence_implies_level8
    (hcarry : CarryOverflowNonPersistence) :
    Level8_CompleteCollatzConjecture := by
  intro n hn
  exact reachesOne_of_strictDescent acceleratedStep
    (fun _ h => acceleratedStep_pos h)
    (strictDescent_of_carryOverflowNonPersistence hcarry) n (by omega)

/-- Conversely, reaching one supplies the value-drop alternative at every
starting value at least three. The hitting time is positive because time zero
would force `n = 1`. -/
theorem carryOverflowNonPersistence_of_level8
    (h8 : Level8_CompleteCollatzConjecture) :
    CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨m, hm⟩ := h8 n (by omega)
  have hmpos : 0 < m := by
    by_contra hmpos
    have hm0 : m = 0 := by omega
    subst m
    have hn1 : n = 1 := by simpa using hm
    omega
  refine ⟨m, by omega, Or.inr ?_⟩
  rw [hm]
  omega

/-- Exact interface audit: with the stated disjunction, the carry principle
is literally equivalent to the complete positive accelerated-Collatz goal.
It is therefore not an independently weaker descent or overflow theorem. -/
theorem carryOverflowNonPersistence_iff_level8 :
    CarryOverflowNonPersistence ↔ Level8_CompleteCollatzConjecture :=
  ⟨carryOverflowNonPersistence_implies_level8, carryOverflowNonPersistence_of_level8⟩

/-! ## Abstract countermodel to reading prefix density as descent

The following sequence is only an arithmetic/size model, not a Collatz orbit.
It has the all-overflow balance (`N = 0`, `S = k`) and satisfies every prefix
density inequality, but its value and size never decrease. Hence the balance
and density consequences above cannot, as standalone arithmetic statements,
imply `CarryOverflowNonPersistence`.
-/

/-- A growing abstract sequence starting at `4`. -/
def abstractOverflowValue (k : ℕ) : ℕ := 2 ^ (k + 2)

/-- All abstract steps are labelled odd for this countermodel. -/
def abstractOverflowOdds (k : ℕ) : ℕ := k

@[simp] theorem abstractOverflowValue_zero : abstractOverflowValue 0 = 4 := by
  norm_num [abstractOverflowValue]

/-- The abstract all-overflow balance holds exactly, with `N = 0`. -/
theorem abstractOverflow_balance (k : ℕ) :
    Nat.size (abstractOverflowValue k) + k + 0 =
      Nat.size (abstractOverflowValue 0) + 2 * abstractOverflowOdds k := by
  rw [abstractOverflowValue_zero, show Nat.size 4 = 3 by decide]
  simp only [abstractOverflowValue, abstractOverflowOdds, Nat.size_pow, Nat.add_zero]
  omega

/-- Every nonempty abstract prefix satisfies the density consequence. -/
theorem abstractOverflow_prefix_density {k : ℕ} (_hk : 0 < k) :
    k ≤ 2 * abstractOverflowOdds k := by
  unfold abstractOverflowOdds
  omega

/-- Nevertheless the abstract sequence has neither a size drop nor a value
drop at any positive time. -/
theorem abstractOverflow_no_descent :
    ¬ ∃ k : ℕ, 0 < k ∧
      (Nat.size (abstractOverflowValue k) < Nat.size (abstractOverflowValue 0) ∨
        abstractOverflowValue k < abstractOverflowValue 0) := by
  rintro ⟨k, _hk, hdrop⟩
  have hvalue : abstractOverflowValue 0 ≤ abstractOverflowValue k := by
    unfold abstractOverflowValue
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsize := Nat.size_le_size hvalue
  rcases hdrop with hs | hv
  · exact (Nat.not_lt_of_ge hsize) hs
  · exact (Nat.not_lt_of_ge hvalue) hv

/-- Combined abstract countermodel: exact balance and all prefix density
inequalities coexist with no descent. -/
theorem abstractOverflow_balance_density_not_descent :
    (∀ k : ℕ, Nat.size (abstractOverflowValue k) + k + 0 =
      Nat.size (abstractOverflowValue 0) + 2 * abstractOverflowOdds k) ∧
    (∀ k : ℕ, 0 < k → k ≤ 2 * abstractOverflowOdds k) ∧
    ¬ ∃ k : ℕ, 0 < k ∧
      (Nat.size (abstractOverflowValue k) < Nat.size (abstractOverflowValue 0) ∨
        abstractOverflowValue k < abstractOverflowValue 0) :=
  ⟨abstractOverflow_balance, fun _ hk => abstractOverflow_prefix_density hk,
    abstractOverflow_no_descent⟩
end CollatzLevel7Carry

namespace CollatzPenultimateBridge
/-!
# An audited two-principle penultimate Collatz bridge

This autonomous component uses only `Mathlib`. It proves reductions, not the
Collatz conjecture. The two open principles are fields of
`PenultimateCollatzBridge`; no inhabitant of either principle is constructed.

The carry principle gives strict descent. Strong induction on the current
natural value then proves Level 8 directly, by concatenating the descent
prefix with the induction witness. It also gives boundedness by the existing
finite-prefix argument. Consequently the Baker field is logically redundant
for the requested conditional Level 8 theorem. Moreover, `carry_iff_level8`
proves that the second open field is itself equivalent to Level 8.

The numerical Baker inequality and its finite actual-orbit exclusions still
do not by themselves prove positive-cycle exclusion: a large-period exclusion
(or a valid comparison implying it) is exposed separately below. No such extra
premise is used in `level7_penultimate_implies_level8`.
-/



open Function

/-- The Terras--Lagarias accelerated Collatz map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the input. -/
def acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ := acceleratedStep^[m] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n m : ℕ) :
    acceleratedOrbit n (m + 1) = acceleratedStep (acceleratedOrbit n m) := by
  exact Function.iterate_succ_apply' acceleratedStep m n

/-- One natural-valued deterministic orbit has a uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- The orbit reaches `1` at some finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- A positive point with some positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x

/-- Every positive periodic point is one of the two trivial-cycle values. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Actual numerical descent at a strictly positive time. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- The requested final positive Collatz statement. -/
def Level8_CompleteCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Actual-orbit exclusion for all positive periods at most `K0`.
This is deliberately not an affine/divisibility-only statement. -/
def FinitePositiveCycleExclusion (K0 : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → k ≤ K0 →
    acceleratedOrbit n k = n → n = 1 ∨ n = 2

/-- The complementary large-period obligation left after finite exclusion. -/
def LargePositiveCycleExclusion (K0 : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → K0 < k →
    acceleratedOrbit n k = n → n = 1 ∨ n = 2

/-- [H] The numerical polynomial Baker lower bound and finite exclusions.
The parameters are explicit so no open numerical constants are asserted.
The power in the denominator is real `rpow`, as indicated by the real exponent. -/
structure EffectiveBakerLogLinearBound (K0 : ℕ) (c kappa : ℝ) : Prop where
  K0_ge_twelve : 12 ≤ K0
  c_pos : 0 < c
  kappa_pos : 0 < kappa
  log_linear_lower : ∀ k S : ℕ, K0 < k → 1 ≤ S → S ≤ k →
    3 ^ S < 2 ^ k →
      c / (k : ℝ) ^ kappa ≤
        (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3
  finite_cycle_exclusion : FinitePositiveCycleExclusion K0

/-- [H] Non-persistence of carry overflow. The first alternative concerns bit
length; the second is actual strict numerical descent. Either alternative gives
positive-time strict descent, hence arrival at `1` by well-founded induction.
Conversely, `Level8_CompleteCollatzConjecture` supplies such a descent. Even the
restriction to the `Nat.size` alternative alone is therefore an equivalent
formulation of `Level8_CompleteCollatzConjecture`, not an independently weaker
asymptotic carry statement. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
      acceleratedOrbit n k < n)

/-- [H] The requested package has exactly these two fields. The closure via
`carry_descent` uses only an assumption equivalent to
`Level8_CompleteCollatzConjecture`, including its `Nat.size`-only form.
`baker_cycle_exclusion` and `smallPeriod19_fin_certificate` belong instead to
the separate finite/diophantine branch for excluding nontrivial cycles; they do
not make Carry a weaker penultimate assumption. -/
structure PenultimateCollatzBridge (K0 : ℕ) (c kappa : ℝ) : Prop where
  baker_cycle_exclusion : EffectiveBakerLogLinearBound K0 c kappa
  carry_descent : CarryOverflowNonPersistence

/-- A smaller bit length forces a smaller natural number. -/
theorem lt_of_size_lt {x n : ℕ} (h : Nat.size x < Nat.size n) : x < n := by
  by_contra hnot
  have hnx : n ≤ x := by omega
  have hs := Nat.size_le_size hnx
  omega

/-- The size alternative in carry non-persistence can be strengthened to
actual numerical descent. -/
theorem strictDescent_of_carryOverflowNonPersistence
    (hcarry : CarryOverflowNonPersistence) : StrictDescent acceleratedStep := by
  intro n hn
  by_cases hn2 : n = 2
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    norm_num [acceleratedOrbit, acceleratedStep]
  have hn3 : 3 ≤ n := by omega
  obtain ⟨k, hk, hsize | hvalue⟩ := hcarry n hn3
  · exact ⟨k, by omega, lt_of_size_lt hsize⟩
  · exact ⟨k, by omega, hvalue⟩

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- Positive accelerated inputs remain positive. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Every accelerated iterate of a positive input is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
  0 < acceleratedOrbit n m := by
  exact iterate_pos (fun _ h => acceleratedStep_pos h) hn m

/-- Positive-time strict descent gives arrival at `1` directly. If a
positive iterate is smaller, strong induction applies to that iterate; the
hitting times concatenate by `Function.iterate_add_apply`. -/
theorem reachesOne_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n) (hdesc : StrictDescent T) :
    ∀ n : ℕ, 0 < n → ReachesOne T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      have hnlt : 1 < n := by omega
      obtain ⟨k, _hk, hk⟩ := hdesc n hnlt
      have hkpos : 0 < T^[k] n := iterate_pos hpos hn k
      obtain ⟨l, hl⟩ := ih (T^[k] n) hk hkpos
      refine ⟨l + k, ?_⟩
      rw [Function.iterate_add_apply, hl]

/-- Carry non-persistence alone therefore implies the requested Level 8
statement. The cases `n = 1` and `n = 2` are handled respectively by the
induction base and `strictDescent_of_carryOverflowNonPersistence`. -/
theorem level8_of_carry (hcarry : CarryOverflowNonPersistence) :
    Level8_CompleteCollatzConjecture := by
  intro n hn
  exact reachesOne_of_strictDescent acceleratedStep
    (fun _ hm => acceleratedStep_pos hm)
    (strictDescent_of_carryOverflowNonPersistence hcarry) n (by omega)

/-- Conversely, Level 8 supplies carry non-persistence: for `n ≥ 3`, the
hitting time of `1` is positive and is a strict-descent witness. -/
theorem carry_of_level8 (hconv : Level8_CompleteCollatzConjecture) :
    CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨k, hk⟩ := hconv n (by omega)
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  exact ⟨k, hkpos, Or.inr (by rw [hk]; omega)⟩

/-- Thus the second open field is exactly as strong as the complete positive
Collatz conclusion, not a proved asymptotic or density weakening of it. -/
theorem carry_iff_level8 :
    CarryOverflowNonPersistence ↔ Level8_CompleteCollatzConjecture :=
  ⟨level8_of_carry, carry_of_level8⟩

/-- **The exact requested two-field conditional closure.** The proof uses only
`carry_descent`; the numerical Baker field need not be strengthened for this
implication. -/
theorem level7_penultimate_implies_level8 {K0 : ℕ} {c kappa : ℝ}
    (h : PenultimateCollatzBridge K0 c kappa) :
    Level8_CompleteCollatzConjecture :=
  level8_of_carry h.carry_descent

/-- Boundedness gives an ordered repetition in a deterministic orbit. -/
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

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Reaching a point with bounded orbit bounds the whole orbit, including its
finite prefix. -/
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

/-- Reaching `1` is sufficient for accelerated-orbit boundedness. -/
theorem boundedOrbit_of_reachesOne {n : ℕ}
    (h : ReachesOne acceleratedStep n) : BoundedOrbit acceleratedStep n :=
  boundedOrbit_of_reaches_bounded h accelerated_one_bounded

/-- Well-founded positive-time descent gives boundedness. -/
theorem boundedOrbit_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1) (hdesc : StrictDescent T) :
    EveryPositiveOrbitBounded T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        rw [hdecomp, Function.iterate_add_apply]
        exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Carry non-persistence gives boundedness of every positive orbit. -/
theorem everyPositiveOrbitBounded_of_carry
    (hcarry : CarryOverflowNonPersistence) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded
    (strictDescent_of_carryOverflowNonPersistence hcarry)

/-- The same carry field of the requested package supplies the intended
boundedness consequence as well. -/
theorem penultimate_bounded {K0 : ℕ} {c kappa : ℝ}
    (h : PenultimateCollatzBridge K0 c kappa) :
    EveryPositiveOrbitBounded acceleratedStep :=
  everyPositiveOrbitBounded_of_carry h.carry_descent

/-- Boundedness and positive-cycle exclusion force a positive orbit to reach
`1`. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  rcases hcycles (T^[i] n) ⟨hi, p, hp, hper⟩ with hone | htwo'
  · exact ⟨i, hone⟩
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', htwo']
    exact htwo

/-- With carry and full positive-cycle exclusion, Level 8 follows. -/
theorem level8_of_carry_and_cycles (hcarry : CarryOverflowNonPersistence)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    Level8_CompleteCollatzConjecture := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) (by omega)
    (everyPositiveOrbitBounded_of_carry hcarry n (by omega))
    hcycles acceleratedStep_two

/-- Every forward value in the accelerated orbit of `1` is `1` or `2`. -/
theorem accelerated_orbit_one_eq_one_or_two (k : ℕ) :
    acceleratedStep^[k] 1 = 1 ∨ acceleratedStep^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hone | htwo
      · rw [hone, acceleratedStep_one]
        exact Or.inr rfl
      · rw [htwo, acceleratedStep_two]
        exact Or.inl rfl

/-- Conversely, Level 8 itself implies full positive-cycle exclusion. -/
theorem onlyTrivialPositiveCycles_of_level8
    (hconv : Level8_CompleteCollatzConjecture) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  obtain ⟨k, hk⟩ := hconv x hx.1
  obtain ⟨p, hp, hper⟩ := hx.2
  have hkp : k ≤ (k + 1) * p := by
    calc
      k = k * 1 := by simp
      _ ≤ k * p := Nat.mul_le_mul_left k hp
      _ ≤ (k + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hmul : acceleratedStep^[(k + 1) * p] x = x := by
    have hmod := Function.IsPeriodicPt.iterate_mod_apply
      (show Function.IsPeriodicPt acceleratedStep p x from hper) ((k + 1) * p)
    simpa using hmod.symm
  have hxiter : acceleratedStep^[(k + 1) * p - k] 1 = x := by
    calc
      acceleratedStep^[(k + 1) * p - k] 1 =
          acceleratedStep^[(k + 1) * p - k] (acceleratedStep^[k] x) :=
        congrArg (acceleratedStep^[(k + 1) * p - k]) hk.symm
      _ = acceleratedStep^[((k + 1) * p - k) + k] x :=
        (Function.iterate_add_apply acceleratedStep ((k + 1) * p - k) k x).symm
      _ = acceleratedStep^[(k + 1) * p] x := by
        rw [show ((k + 1) * p - k) + k = (k + 1) * p by omega]
      _ = x := hmul
  have hmem := accelerated_orbit_one_eq_one_or_two ((k + 1) * p - k)
  rw [hxiter] at hmem
  exact hmem

/-- Level 8 always implies positive-cycle exclusion. Together with the direct
converse from carry, this gives the following (redundant) equivalence. -/
theorem level8_iff_cycles_of_carry (hcarry : CarryOverflowNonPersistence) :
    Level8_CompleteCollatzConjecture ↔ OnlyTrivialPositiveCycles acceleratedStep := by
  constructor
  · exact onlyTrivialPositiveCycles_of_level8
  · exact level8_of_carry_and_cycles hcarry

/-- Finite and large actual-period exclusions combine by a two-way split. -/
theorem onlyTrivialPositiveCycles_of_finite_and_large {K0 : ℕ}
    (hfinite : FinitePositiveCycleExclusion K0)
    (hlarge : LargePositiveCycleExclusion K0) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  by_cases hsmall : p ≤ K0
  · exact hfinite x p hx.1 hp hsmall hper
  · exact hlarge x p hx.1 (by omega) hper

/-- A valid proof of the large-period comparison would supply precisely the
missing premise here. The numerical Baker field itself is not unfolded into
an unjustified cycle-exclusion proof. -/
theorem onlyTrivialPositiveCycles_of_baker_and_large {K0 : ℕ} {c kappa : ℝ}
    (hB : EffectiveBakerLogLinearBound K0 c kappa)
    (hlarge : LargePositiveCycleExclusion K0) :
    OnlyTrivialPositiveCycles acceleratedStep :=
  onlyTrivialPositiveCycles_of_finite_and_large hB.finite_cycle_exclusion hlarge

/-- Checked conditional Level 8 closure using only the two-field package and
its separately named remaining cycle obligation. -/
theorem level8_of_penultimate_and_cycles {K0 : ℕ} {c kappa : ℝ}
    (h : PenultimateCollatzBridge K0 c kappa)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    Level8_CompleteCollatzConjecture :=
  level8_of_carry_and_cycles h.carry_descent hcycles

/-- Adding large-period exclusion to the Baker input makes the full reduction
checkable. -/
theorem level8_of_penultimate_and_large {K0 : ℕ} {c kappa : ℝ}
    (h : PenultimateCollatzBridge K0 c kappa)
    (hlarge : LargePositiveCycleExclusion K0) :
    Level8_CompleteCollatzConjecture :=
  level8_of_penultimate_and_cycles h
    (onlyTrivialPositiveCycles_of_baker_and_large h.baker_cycle_exclusion hlarge)

/-- A redundant interface equivalence: both sides are already available from
an inhabitant of the two-field package via `level7_penultimate_implies_level8`. -/
theorem level8_iff_cycles_of_penultimate {K0 : ℕ} {c kappa : ℝ}
    (h : PenultimateCollatzBridge K0 c kappa) :
    Level8_CompleteCollatzConjecture ↔ OnlyTrivialPositiveCycles acceleratedStep :=
  level8_iff_cycles_of_carry h.carry_descent

/-- `n = 1` reaches one at time zero; no carry principle is needed. -/
theorem reachesOne_one : ReachesOne acceleratedStep 1 := ⟨0, rfl⟩

/-- `n = 2` reaches one after one accelerated step. -/
theorem reachesOne_two : ReachesOne acceleratedStep 2 := by
  exact ⟨1, acceleratedStep_two⟩

/-- Zero is fixed and never reaches one, so the positivity restriction is
necessary. -/
theorem acceleratedOrbit_zero_start (m : ℕ) : acceleratedOrbit 0 m = 0 := by
  exact (show Function.IsFixedPt acceleratedStep 0 from acceleratedStep_zero).iterate m

theorem zero_never_reachesOne : ¬ ReachesOne acceleratedStep 0 := by
  rintro ⟨k, hk⟩
  change acceleratedOrbit 0 k = 1 at hk
  rw [acceleratedOrbit_zero_start] at hk
  norm_num at hk
end CollatzPenultimateBridge

namespace CollatzLevel7FiniteKernel
/-!
# Autonomous finite-kernel component for Level 7

This file proves two different things, and keeps them separate:

* an affine correction bound `n ≤ 572` for period at most `19`;
* an ordinary-`decide` certificate for the *actual* accelerated orbit on the
  resulting finite rectangle.

The conclusion is only exclusion of nontrivial positive cycles with a period
at most `19`.  It is not a proof of `OnlyTrivialPositiveCycles`, nor of the
Collatz conjecture.  An explicit affine countermodel shows why the arithmetic
bound alone cannot replace the orbit certificate.  No native decision
procedure or project-level import is used.
-/



/-- The Terras--Lagarias accelerated map, exactly as in Levels 3 and 6. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Number of odd terms before time `k`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

/-- Böhm--Sontacchi additive correction; there is no truncated subtraction. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if acceleratedOrbit n k % 2 = 0 then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleOdds_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  simp [cycleOdds, h]

theorem cycleOdds_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]

theorem cycleCorrection_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleCorrection n (k + 1) = cycleCorrection n k := by
  simp [cycleCorrection, h]

theorem cycleCorrection_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleCorrection n (k + 1) = 3 * cycleCorrection n k + 2 ^ k := by
  simp [cycleCorrection, h]

/-- The exact affine orbit identity, proved directly in `ℕ`. -/
theorem two_pow_mul_orbit_eq_three_pow_mul_add_correction (n : ℕ) :
    ∀ k : ℕ, 2 ^ k * acceleratedOrbit n k =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · have hstep : 2 * acceleratedStep (acceleratedOrbit n k) =
            acceleratedOrbit n k := by
          simp only [acceleratedStep, h, ↓reduceIte]
          omega
        rw [acceleratedOrbit_succ, cycleOdds_succ_of_even h,
          cycleCorrection_succ_of_even h]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * acceleratedOrbit n k := by rw [hstep]
          _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := ih
      · have hstep : 2 * acceleratedStep (acceleratedOrbit n k) =
            3 * acceleratedOrbit n k + 1 := by
          simp only [acceleratedStep, h, ↓reduceIte]
          omega
        rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd h,
          cycleCorrection_succ_of_odd h]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by
            rw [pow_succ]
            linear_combination (2 ^ k) * hstep
          _ = 3 * (3 ^ cycleOdds n k * n + cycleCorrection n k) + 2 ^ k := by
            rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
              (3 * cycleCorrection n k + 2 ^ k) := by ring

/-- The additive equation attached to an actual closed orbit. -/
theorem cycle_eq_add {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    2 ^ k * n = 3 ^ cycleOdds n k * n + cycleCorrection n k := by
  simpa [hcycle] using two_pow_mul_orbit_eq_three_pow_mul_add_correction n k

/-- There are at most `k` odd steps before time `k`. -/
theorem cycleOdds_le (n : ℕ) (k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h]
        exact ih.trans (Nat.le_succ k)
      · rw [cycleOdds_succ_of_odd h]
        exact Nat.succ_le_succ ih

/-- Sharp subtraction-free scaled correction bound from Level 6. -/
theorem cycleCorrection_scaled_bound (n : ℕ) (k : ℕ) :
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
      3 ^ cycleOdds n k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h, cycleCorrection_succ_of_even h]
        calc
          2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ (k + 1)) ≤
              2 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            nlinarith [Nat.zero_le (2 ^ cycleOdds n k * cycleCorrection n k)]
          _ ≤ 2 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 3 ^ cycleOdds n k * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring
      · rw [cycleOdds_succ_of_odd h, cycleCorrection_succ_of_odd h]
        calc
          2 ^ (cycleOdds n k + 1) *
                (3 * cycleCorrection n k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            ring
          _ ≤ 6 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 6 ih
          _ = 3 ^ (cycleOdds n k + 1) * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring

/-- Abstract affine data.  These hypotheses do not say that `S` and `C` came
from a parity word, much less from the actual Collatz orbit. -/
def AffineCycleData (n k S C : ℕ) : Prop :=
  2 ^ k * n = 3 ^ S * n + C ∧
    2 ^ S * (C + 2 ^ k) ≤ 3 ^ S * 2 ^ k

/-- Finite affine/divisibility arithmetic gives the uniform bound `n ≤ 572`.
The worst case is `k = 16`, `S = 10`; no real logarithm or division is used. -/
theorem affine_cycle_le_572_of_period_le_19 {n k S C : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hk19 : k ≤ 19) (hSk : S ≤ k)
    (hdata : AffineCycleData n k S C) : n ≤ 572 := by
  rcases hdata with ⟨heq, hbound⟩
  have hS19 : S ≤ 19 := hSk.trans hk19
  interval_cases hSval : S <;> interval_cases k <;>
    norm_num at heq hbound ⊢ <;> omega

/-- An actual closed orbit supplies the abstract affine data with its own odd
count and correction. -/
theorem affineCycleData_of_cycle {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    AffineCycleData n k (cycleOdds n k) (cycleCorrection n k) :=
  ⟨cycle_eq_add hcycle, cycleCorrection_scaled_bound n k⟩

/-- Uniform height bound for an actual positive closed orbit of period at most
`19`.  This theorem alone does not exclude any orbit. -/
theorem cycle_le_572_of_period_le_19 {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hk19 : k ≤ 19) (hcycle : acceleratedOrbit n k = n) : n ≤ 572 := by
  exact affine_cycle_le_572_of_period_le_19 hn hk hk19 (cycleOdds_le n k)
    (affineCycleData_of_cycle hcycle)

set_option maxRecDepth 1000000 in
/-- Exhaustive actual-orbit certificate.  The proof is ordinary kernel
`decide`; no external or code-generating decision procedure is used. -/
theorem smallPeriod19_fin_certificate :
    ∀ n : Fin 573, ∀ k : Fin 20,
      3 ≤ n.val → 1 ≤ k.val → acceleratedOrbit n.val k.val ≠ n.val := by
  set_option maxHeartbeats 4000000 in
    decide

/-- Actual-orbit exclusion for every value at least three and every positive
period at most `19`. -/
theorem no_cycle_of_three_le_of_period_le_19 {n k : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hk19 : k ≤ 19) : acceleratedOrbit n k ≠ n := by
  intro hcycle
  have hn572 : n ≤ 572 :=
    cycle_le_572_of_period_le_19 (by omega) (by omega) hk19 hcycle
  have hcert := smallPeriod19_fin_certificate
    (⟨n, by omega⟩ : Fin 573) (⟨k, by omega⟩ : Fin 20) hn hk
  exact hcert hcycle

/-- Both representatives of the trivial accelerated two-cycle survive the
finite exclusion. -/
theorem trivial_cycle_witnesses_preserved :
    (acceleratedOrbit 1 2 = 1 ∧ cycleOdds 1 2 = 1) ∧
      (acceleratedOrbit 2 2 = 2 ∧ cycleOdds 2 2 = 1) := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds]

/-- The only positive points having an accelerated period between one and
`19` are `1` and `2`.  Longer periods are not addressed. -/
theorem eq_one_or_two_of_cycle_of_period_le_19 {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hk19 : k ≤ 19) (hcycle : acceleratedOrbit n k = n) :
    n = 1 ∨ n = 2 := by
  by_cases hn3 : 3 ≤ n
  · exact (no_cycle_of_three_le_of_period_le_19 hn3 hk hk19 hcycle).elim
  · omega

/-- This abstract affine model has `n ≥ 3`, so affine/divisibility checks are
not, by themselves, actual-orbit exclusion. -/
theorem affine_countermodel_3_5_3_15 : AffineCycleData 3 5 3 15 := by
  norm_num [AffineCycleData]

/-- The same numerical parameters do not describe a closed actual orbit. -/
theorem affine_countermodel_actual_orbit : acceleratedOrbit 3 5 = 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep]

/-- The affine countermodel also has the wrong actual odd count and correction. -/
theorem affine_countermodel_actual_parameters :
    cycleOdds 3 5 = 2 ∧ cycleCorrection 3 5 = 5 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds, cycleCorrection]

/-- The affine height bound is attained at the worst parameters `(k,S)=(16,10)`.
This is an abstract arithmetic witness, not an actual closed orbit. -/
theorem affine_bound_sharp_witness : AffineCycleData 572 16 10 3710564 := by
  norm_num [AffineCycleData]

/-- Increasing that witness to `573` violates the scaled correction bound, so
`572` is the exact integer cutoff for the abstract finite arithmetic. -/
theorem affine_bound_sharp_failure : ¬ AffineCycleData 573 16 10 3717051 := by
  norm_num [AffineCycleData]

/-- The denominator-`19` continued-fraction ratio is `12 / 19`. -/
theorem denominator_19_ratio : (12 / 19 : ℚ).den = 19 := by
  norm_num

/-- The denominator-`19` convergent is on the wrong side for a positive
correction: `2^19 < 3^12`.  This is only an integer power check, not the
actual-orbit period-`19` certificate above. -/
theorem denominator_19_ratio_has_negative_gap : 2 ^ 19 < 3 ^ 12 := by
  norm_num

/-- More generally, an actual positive closed orbit of period `19` has at most
`11` odd steps. -/
theorem cycleOdds_le_11_of_period_19 {n : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n 19 = n) : cycleOdds n 19 ≤ 11 := by
  by_contra! h
  have h12 : 12 ≤ cycleOdds n 19 := by omega
  have hpow : 3 ^ 12 ≤ 3 ^ cycleOdds n 19 :=
    Nat.pow_le_pow_right (by norm_num) h12
  have hgap : 2 ^ 19 < 3 ^ cycleOdds n 19 :=
    denominator_19_ratio_has_negative_gap.trans_le hpow
  have hmul : 2 ^ 19 * n < 3 ^ cycleOdds n 19 * n :=
    Nat.mul_lt_mul_of_pos_right hgap hn
  have heq := cycle_eq_add hcycle
  omega
end CollatzLevel7FiniteKernel

namespace CollatzLevel7SharpDelta
/-!
# Sharp correction-controlled bounds for the logarithmic gap

This autonomous Level 7 component proves only arithmetic consequences of an
integer cycle equation and the sharp correction inequality. It does not
assert either a Baker lower bound or the Collatz conjecture.
-/



/-- The signed logarithmic gap associated with exponents `k` and `S`. -/
noncomputable def logDelta (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- A strict power comparison forces the exponent comparison needed to cast
`k - S` without truncation. -/
theorem exponent_lt_of_three_pow_lt_two_pow {k S : ℕ}
    (hpow : 3 ^ S < 2 ^ k) : S < k := by
  by_contra! hks
  have hbase : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
  have hexponent : 3 ^ k ≤ 3 ^ S := Nat.pow_le_pow_right (by omega) hks
  omega

/-- Exact real cast of the Nat-subtraction cycle equation. -/
theorem cycle_equation_real {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C) :
    (n : ℝ) * ((2 : ℝ) ^ k - (3 : ℝ) ^ S) = (C : ℝ) := by
  have heqR : (n : ℝ) * (((2 ^ k - 3 ^ S : ℕ) : ℝ)) = (C : ℝ) := by
    exact_mod_cast heq
  rw [Nat.cast_sub hpow.le] at heqR
  norm_num at heqR ⊢
  exact heqR

/-- Exact real cast of the sharp correction bound. -/
theorem correction_bound_real {k S C : ℕ}
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    (C : ℝ) + (2 : ℝ) ^ k ≤ (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by
  have hcorrR : ((C + 2 ^ k : ℕ) : ℝ) ≤
      ((3 ^ S * 2 ^ (k - S) : ℕ) : ℝ) := by exact_mod_cast hcorr
  norm_num at hcorrR ⊢
  exact hcorrR

/-- The sharp correction inequality gives a subtraction-free bound on the
positive exponential gap. -/
theorem scaled_gap_bound {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    ((n : ℝ) + 1) * ((2 : ℝ) ^ k - (3 : ℝ) ^ S) ≤
      (3 : ℝ) ^ S * ((2 : ℝ) ^ (k - S) - 1) := by
  have heqR := cycle_equation_real hpow heq
  have hcorrR := correction_bound_real hcorr
  nlinarith

/-- Dividing `scaled_gap_bound` by the positive quantities `3 ^ S` and `n+1`
gives the exact normalized-gap estimate. -/
theorem normalized_gap_le {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≤
      ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ h3 hn1]
  simpa [mul_comm] using scaled_gap_bound hpow heq hcorr

/-- For `n ≥ 3`, the normalized gap is at most `(2 ^ (k-S) - 1) / 4`. -/
theorem normalized_gap_le_quarter {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≤
      ((2 : ℝ) ^ (k - S) - 1) / 4 := by
  have hQ : (1 : ℝ) < (2 : ℝ) ^ (k - S) := by
    have hSk : S < k := exponent_lt_of_three_pow_lt_two_pow hpow
    have hpos : 0 < k - S := Nat.sub_pos_iff_lt.mpr hSk
    exact one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hpos)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply (normalized_gap_le hpow heq hcorr).trans
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by norm_num : (0 : ℝ) < 4)]
  nlinarith

/-- The normalized estimate is not weaker than the real correction bound:
it is exactly equivalent to it after the cycle equation is used. -/
theorem normalized_gap_le_iff_correction_real {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C) :
    ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≤
      ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) ↔
    (C : ℝ) + (2 : ℝ) ^ k ≤ (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have heqR := cycle_equation_real hpow heq
  rw [div_le_div_iff₀ h3 hn1]
  constructor <;> intro h <;> nlinarith

/-- Consequently, the normalized estimate also implies the original Nat
correction bound. -/
theorem correction_bound_of_normalized_gap_le {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (h : ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≤
      ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1)) :
    C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S) := by
  have hR := (normalized_gap_le_iff_correction_real hpow heq).mp h
  exact_mod_cast hR

/-- Equality in the normalized estimate is likewise equivalent to equality
in the correction bound. -/
theorem normalized_gap_eq_iff_correction_real {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C) :
    ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S =
      ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) ↔
    (C : ℝ) + (2 : ℝ) ^ k = (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have heqR := cycle_equation_real hpow heq
  rw [div_eq_div_iff h3.ne' hn1.ne']
  constructor <;> intro h <;> nlinarith

/-- The logarithmic gap is exactly the logarithm of the power ratio. -/
theorem logDelta_eq_log_ratio (k S : ℕ) :
    logDelta k S = Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rfl

/-- Sharp logarithmic consequence of the correction bound, retaining `n`. -/
theorem logDelta_le_log_one_add {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S ≤ Real.log
      (1 + ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1)) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hratio : ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    field_simp [ne_of_gt h3]
    ring
  rw [logDelta_eq_log_ratio]
  apply Real.log_le_log (by positivity)
  rw [hratio]
  nlinarith [normalized_gap_le hpow heq hcorr]

/-- The same sharp bound using only `k,S` after applying `n ≥ 3`. -/
theorem logDelta_le_log_quarter {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S ≤ Real.log
      (1 + ((2 : ℝ) ^ (k - S) - 1) / 4) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hratio : ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    field_simp [ne_of_gt h3]
    ring
  rw [logDelta_eq_log_ratio]
  apply Real.log_le_log (by positivity)
  rw [hratio]
  nlinarith [normalized_gap_le_quarter hn hpow heq hcorr]

/-- The `n ≥ 3` logarithmic estimate in closed rational form. -/
theorem logDelta_le_log_two_pow_add_three_div_four {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S ≤ Real.log (((2 : ℝ) ^ (k - S) + 3) / 4) := by
  have hr : 1 + ((2 : ℝ) ^ (k - S) - 1) / 4 =
      ((2 : ℝ) ^ (k - S) + 3) / 4 := by ring
  rw [← hr]
  exact logDelta_le_log_quarter hn hpow heq hcorr

/-- If the correction inequality is an equality, then so is the sharp
logarithmic estimate retaining `n`. No Diophantine attainment is asserted. -/
theorem logDelta_eq_log_one_add_of_correction_eq {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k = 3 ^ S * 2 ^ (k - S)) :
    logDelta k S = Real.log
      (1 + ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1)) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hratio : ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    field_simp [ne_of_gt h3]
    ring
  have hcorrR : (C : ℝ) + (2 : ℝ) ^ k =
      (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by exact_mod_cast hcorr
  have hnorm := (normalized_gap_eq_iff_correction_real hpow heq).mpr hcorrR
  rw [logDelta_eq_log_ratio, hratio, hnorm]

/-- The strict power comparison also makes the logarithmic gap positive. -/
theorem logDelta_pos_of_three_pow_lt_two_pow {k S : ℕ}
    (hpow : 3 ^ S < 2 ^ k) : 0 < logDelta k S := by
  have hpowR : (3 : ℝ) ^ S < (2 : ℝ) ^ k := by exact_mod_cast hpow
  rw [logDelta_eq_log_ratio]
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ S)]
  simpa using hpowR

/-- Weaker linear bound, strict because `log(1+x) < x` for positive `x`. -/
theorem logDelta_lt_linear {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S < ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hpowR : (3 : ℝ) ^ S < (2 : ℝ) ^ k := by exact_mod_cast hpow
  have hgap : (0 : ℝ) < ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S :=
    div_pos (sub_pos.mpr hpowR) h3
  have hne : 1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≠ 1 := by
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (by linarith :
    (0 : ℝ) < 1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) hne
  have hratio : ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    field_simp [ne_of_gt h3]
    ring
  have hdelta : logDelta k S =
      Real.log (1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) := by
    rw [logDelta_eq_log_ratio, hratio]
  have hloglt : Real.log (1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) <
      ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    convert hlog using 1
    ring
  rw [hdelta]
  exact hloglt.trans_le (normalized_gap_le hpow heq hcorr)

/-- The requested explicit upper bound depending only on `k,S`. -/
theorem logDelta_lt_two_pow_sub_one_div_four {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S < ((2 : ℝ) ^ (k - S) - 1) / 4 := by
  have hQ : (1 : ℝ) < (2 : ℝ) ^ (k - S) := by
    have hSk : S < k := exponent_lt_of_three_pow_lt_two_pow hpow
    have hpos : 0 < k - S := Nat.sub_pos_iff_lt.mpr hSk
    exact one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hpos)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply (logDelta_lt_linear hpow heq hcorr).trans_le
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by norm_num : (0 : ℝ) < 4)]
  nlinarith

/-- A convenient weaker form with no subtraction in the numerator. -/
theorem logDelta_lt_two_pow_div_four {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S < (2 : ℝ) ^ (k - S) / 4 := by
  have h := logDelta_lt_two_pow_sub_one_div_four hn hpow heq hcorr
  have hQ : (0 : ℝ) ≤ (2 : ℝ) ^ (k - S) := by positivity
  linarith

/-- Degenerate data show why the strict power comparison is indispensable:
all the other Nat hypotheses hold at `k=S=C=0`, but the strict bound would
assert `0 < 0`. -/
theorem degenerate_zero_data :
    3 ≤ (3 : ℕ) ∧
    3 * (2 ^ 0 - 3 ^ 0) = 0 ∧
    0 + 2 ^ 0 ≤ 3 ^ 0 * 2 ^ (0 - 0) ∧
    logDelta 0 0 = 0 ∧
    ((2 : ℝ) ^ (0 - 0) - 1) / 4 = 0 := by
  norm_num [logDelta]
end CollatzLevel7SharpDelta

namespace CollatzLevel7Countermodels
/-!
# Abstract correction/Baker audit for Level 7

The data below are abstract Diophantine data. Nothing in this file asserts
that they arise from a Collatz orbit. No Collatz cycle is constructed.
-/


/-- The logarithmic numerator in the Level 7 comparison. -/
noncomputable def delta (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- The sharp consequence of the correction bound at height at least three.
All subtraction in the conclusion is real subtraction. -/
theorem delta_le_sharp_upper {k S n : ℕ} {C : ℝ}
    (hn : 3 ≤ n)
    (hgap : (3 : ℝ) ^ S < (2 : ℝ) ^ k)
    (hcycle : (n : ℝ) * ((2 : ℝ) ^ k - (3 : ℝ) ^ S) = C)
    (hcorrection : C + (2 : ℝ) ^ k ≤
      (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S)) :
    delta k S ≤ Real.log ((2 : ℝ) ^ (k - S) + 3) - 2 * Real.log 2 := by
  have hA : (0 : ℝ) < 2 ^ k := by positivity
  have hB : (0 : ℝ) < 3 ^ S := by positivity
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD : (0 : ℝ) ≤ (2 : ℝ) ^ k - 3 ^ S := sub_nonneg.mpr hgap.le
  have hcorr : (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) + 2 ^ k ≤
      3 ^ S * 2 ^ (k - S) := by rw [hcycle]; exact hcorrection
  have hthree : 3 * ((2 : ℝ) ^ k - 3 ^ S) ≤
      (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) :=
    mul_le_mul_of_nonneg_right hnR hD
  have hkey : 4 * (2 : ℝ) ^ k ≤ 3 ^ S * (2 ^ (k - S) + 3) := by
    nlinarith
  have hratio : (2 : ℝ) ^ k / 3 ^ S ≤ (2 ^ (k - S) + 3) / 4 := by
    apply (div_le_div_iff₀ hB (by norm_num)).2
    nlinarith
  calc
    delta k S = Real.log ((2 : ℝ) ^ k / 3 ^ S) := by
      rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB), Real.log_pow, Real.log_pow]
      rfl
    _ ≤ Real.log ((2 ^ (k - S) + 3) / 4) :=
      Real.log_le_log (by positivity) hratio
    _ = Real.log ((2 : ℝ) ^ (k - S) + 3) - 2 * Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num : (4 : ℝ) ≠ 0)]
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      rw [hlog4]

/-- The same sharp bound directly from the natural/integer formulation used
in the Level 7 request. -/
theorem delta_le_sharp_upper_nat {k S n C : ℕ}
    (hn : 3 ≤ n) (hgap : 3 ^ S < 2 ^ k)
    (hcycle : (n : ℤ) * ((2 : ℤ) ^ k - 3 ^ S) = (C : ℤ))
    (hcorrection : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    delta k S ≤ Real.log ((2 : ℝ) ^ (k - S) + 3) - 2 * Real.log 2 := by
  have hgapR : (3 : ℝ) ^ S < (2 : ℝ) ^ k := by exact_mod_cast hgap
  have hcycleR : (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) = (C : ℝ) := by
    exact_mod_cast hcycle
  have hcorrectionR : (C : ℝ) + (2 : ℝ) ^ k ≤
      (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by
    exact_mod_cast hcorrection
  exact delta_le_sharp_upper hn hgapR hcycleR hcorrectionR

/-- At height exactly three the upper bound is equivalent to the correction
inequality. Thus no stronger general bound can be extracted from these
hypotheses by this comparison alone. -/
theorem correction_iff_sharp_upper_at_three {k S : ℕ} {C : ℝ}
    (hgap : (3 : ℝ) ^ S < (2 : ℝ) ^ k)
    (hcycle : (3 : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) = C) :
    C + (2 : ℝ) ^ k ≤ (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) ↔
      delta k S ≤ Real.log ((2 : ℝ) ^ (k - S) + 3) - 2 * Real.log 2 := by
  constructor
  · exact delta_le_sharp_upper (n := 3) (by norm_num) hgap hcycle
  · intro hdelta
    have hA : (0 : ℝ) < 2 ^ k := by positivity
    have hB : (0 : ℝ) < 3 ^ S := by positivity
    have hdeltaLog : delta k S = Real.log ((2 : ℝ) ^ k / 3 ^ S) := by
      rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB), Real.log_pow, Real.log_pow]
      rfl
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hupper : Real.log ((2 : ℝ) ^ (k - S) + 3) - 2 * Real.log 2 =
        Real.log (((2 : ℝ) ^ (k - S) + 3) / 4) := by
      rw [Real.log_div (by positivity) (by norm_num : (4 : ℝ) ≠ 0), hlog4]
    rw [hdeltaLog, hupper] at hdelta
    have hratio : (2 : ℝ) ^ k / 3 ^ S ≤ (2 ^ (k - S) + 3) / 4 :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hdelta
    have hkey : 4 * (2 : ℝ) ^ k ≤ 3 ^ S * (2 ^ (k - S) + 3) := by
      have h := (div_le_div_iff₀ hB (by norm_num : (0 : ℝ) < 4)).mp hratio
      nlinarith
    rw [← hcycle]
    nlinarith

/-- The correction data for the family `(n,k,S) = (3,2t,t)`.
Nat subtraction is used only here; `familyC_add` makes its truncation
explicit and harmless. -/
def familyC (t : ℕ) : ℕ := 3 * (4 ^ t - 3 ^ t)

theorem three_pow_le_four_pow (t : ℕ) : 3 ^ t ≤ 4 ^ t := by
  exact Nat.pow_le_pow_left (by norm_num) t

theorem familyC_add (t : ℕ) : familyC t + 3 * 3 ^ t = 3 * 4 ^ t := by
  unfold familyC
  have h := three_pow_le_four_pow t
  omega

theorem family_power_gap {t : ℕ} (ht : 0 < t) : 3 ^ t < 2 ^ (2 * t) := by
  have h : 3 ^ t < 4 ^ t := Nat.pow_lt_pow_left (by norm_num) (Nat.ne_of_gt ht)
  simpa [pow_mul] using h

/-- An auxiliary exponential inequality, proved by ordinary induction. -/
theorem four_mul_four_pow_le_six_pow {t : ℕ} (ht : 4 ≤ t) :
    4 * 4 ^ t ≤ 6 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
      simp only [pow_succ]
      nlinarith [Nat.zero_le (6 ^ t)]

/-- The exact correction inequality for every member with `t ≥ 3`, in a
normal form without products of truncated subtractions. -/
theorem family_correction_key {t : ℕ} (ht : 3 ≤ t) :
    4 * 4 ^ t ≤ 6 ^ t + 3 * 3 ^ t := by
  by_cases h4 : 4 ≤ t
  · have h := four_mul_four_pow_le_six_pow h4
    nlinarith [Nat.zero_le (3 * 3 ^ t)]
  · have ht3 : t = 3 := by omega
    subst t
    norm_num

theorem family_cycle_eq (t : ℕ) :
    (3 : ℤ) * ((2 : ℤ) ^ (2 * t) - 3 ^ t) = (familyC t : ℤ) := by
  have hnorm : (2 : ℤ) ^ (2 * t) = 4 ^ t := by
    rw [pow_mul]
    norm_num
  rw [hnorm]
  have hnat := familyC_add t
  have hint : (familyC t : ℤ) + 3 * 3 ^ t = 3 * 4 ^ t := by
    exact_mod_cast hnat
  linarith

theorem family_correction_bound {t : ℕ} (ht : 3 ≤ t) :
    familyC t + 2 ^ (2 * t) ≤ 3 ^ t * 2 ^ (2 * t - t) := by
  have htime : 2 * t - t = t := by omega
  rw [htime]
  simp only [← mul_pow, Nat.reduceMul]
  have hnorm : 2 ^ (2 * t) = 4 ^ t := by
    rw [pow_mul]
    norm_num
  rw [hnorm]
  have hadd := familyC_add t
  have hkey := family_correction_key ht
  omega

/-- The family has a gap growing linearly in `t`. -/
theorem family_delta (t : ℕ) :
    delta (2 * t) t = (t : ℝ) * Real.log (4 / 3) := by
  rw [delta]
  have hlog : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog]
  push_cast
  ring

theorem one_fifth_lt_log_four_div_three : (1 : ℝ) / 5 < Real.log (4 / 3) := by
  have hlog : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog]
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- A concrete polynomial Baker lower bound holds on the whole infinite
family. Thus the correction inequality cannot refute even this bound by an
order-of-growth argument. -/
theorem family_baker_exponent_one {t : ℕ} (ht : 3 ≤ t) :
    (1 : ℝ) / ((2 * t : ℕ) : ℝ) ^ (1 : ℕ) ≤ delta (2 * t) t := by
  have htR : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have hden : (0 : ℝ) < (((2 * t : ℕ) : ℝ) ^ (1 : ℕ)) := by
    push_cast
    positivity
  apply (div_le_iff₀ hden).2
  rw [family_delta]
  have hlog := one_fifth_lt_log_four_div_three
  push_cast
  nlinarith [mul_nonneg (le_of_lt htpos) (le_of_lt (sub_pos.mpr hlog))]

/-- For every fixed positive numerator and every natural polynomial exponent,
a tail of the abstract family satisfies the proposed Baker lower bound. -/
theorem exists_family_tail_baker (c : ℝ) (hc : 0 < c) (kappa : ℕ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      c / ((2 * t : ℕ) : ℝ) ^ kappa ≤ delta (2 * t) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (5 * c)
  refine ⟨max 3 N, fun t ht => ?_⟩
  have htN : N ≤ t := (le_max_right 3 N).trans ht
  have htR : 5 * c ≤ (t : ℝ) := by
    have hcast : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast htN
    linarith
  have hbase : (1 : ℝ) ≤ (((2 * t : ℕ) : ℝ)) := by
    exact_mod_cast (show 1 ≤ 2 * t by
      have : 3 ≤ t := (le_max_left 3 N).trans ht
      omega)
  have hden : (1 : ℝ) ≤ (((2 * t : ℕ) : ℝ) ^ kappa) := one_le_pow₀ hbase
  apply (div_le_self hc.le hden).trans
  rw [family_delta]
  have hlog := one_fifth_lt_log_four_div_three
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ t by positivity)
    (le_of_lt (sub_pos.mpr hlog))]

/-- All non-logarithmic hypotheses are simultaneously satisfied by every
member with `t ≥ 3`. -/
theorem family_abstract_data {t : ℕ} (ht : 3 ≤ t) :
    1 ≤ t ∧ t ≤ 2 * t ∧ 3 ^ t < 2 ^ (2 * t) ∧
      (3 : ℤ) * ((2 : ℤ) ^ (2 * t) - 3 ^ t) = (familyC t : ℤ) ∧
      familyC t + 2 ^ (2 * t) ≤ 3 ^ t * 2 ^ (2 * t - t) := by
  exact ⟨by omega, by omega, family_power_gap (by omega), family_cycle_eq t,
    family_correction_bound ht⟩

/-- The integer and natural-number family data cast exactly to the real
interface of the general sharp upper bound. -/
theorem family_delta_le_sharp_upper {t : ℕ} (ht : 3 ≤ t) :
    delta (2 * t) t ≤ Real.log ((2 : ℝ) ^ t + 3) - 2 * Real.log 2 := by
  have hgap : (3 : ℝ) ^ t < (2 : ℝ) ^ (2 * t) := by
    exact_mod_cast family_power_gap (by omega : 0 < t)
  have hcycle : (3 : ℝ) * ((2 : ℝ) ^ (2 * t) - 3 ^ t) = (familyC t : ℝ) := by
    exact_mod_cast family_cycle_eq t
  have hcorrection : (familyC t : ℝ) + (2 : ℝ) ^ (2 * t) ≤
      (3 : ℝ) ^ t * (2 : ℝ) ^ (2 * t - t) := by
    exact_mod_cast family_correction_bound ht
  have h := delta_le_sharp_upper (n := 3) (C := (familyC t : ℝ))
    (by norm_num) hgap hcycle hcorrection
  rw [show 2 * t - t = t by omega] at h
  exact h
end CollatzLevel7Countermodels

namespace CollatzLevel7BakerRhinAudit
/-!
# Level 7: elementary Baker/Rhin interface audit

This autonomous component proves only algebraic normalizations and the exact
same-witness comparison needed for a conditional cycle exclusion. The two
propositions `ExponentialTwoLogBound` and `OddCountPolynomialBound` are input
shapes, not theorems asserted here. In particular, this file does not claim to
formalize Matveev's, Baker's, or Rhin's theorem, and it proves nothing
unconditional about Collatz cycles.
-/



noncomputable section

/-- The two-term logarithmic form attached to exponents `k` and `S`. -/
def logGap (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- The requested polynomial lower-bound tail, with no finite-cycle exclusion
silently included. The power is `Real.rpow`, since `κ : ℝ`. -/
def EffectiveBakerLogLinearTail (c κ : ℝ) (K0 : ℕ) : Prop :=
  0 < c ∧ 0 < κ ∧
    ∀ k S : ℕ, K0 < k → 1 ≤ S → S ≤ k → 3 ^ S < 2 ^ k →
      c / (k : ℝ) ^ κ ≤ logGap k S

/-- Input shape of an explicit exponential lower bound with coefficient height
`max k S`. This is a hypothesis interface, not a proved theorem. -/
def ExponentialTwoLogBound (A : ℝ) : Prop :=
  ∀ k S : ℕ, 0 < k → 0 < S → logGap k S ≠ 0 →
    Real.exp (-A * (1 + Real.log (max k S : ℕ))) < |logGap k S|

/-- Input shape normalized using the odd count `S`. Any application to actual
cycle data must separately justify that this input is available on that data. -/
def OddCountPolynomialBound (a κ : ℝ) : Prop :=
  0 < a ∧ 0 < κ ∧
    ∀ k S : ℕ, 0 < k → 0 < S → logGap k S ≠ 0 →
      a / (S : ℝ) ^ κ < |logGap k S|

/-- Exact conversion of the Matveev-shaped exponential expression to a
polynomial denominator. -/
theorem exp_neg_mul_one_add_log (A B : ℝ) (hB : 0 < B) :
    Real.exp (-A * (1 + Real.log B)) = Real.exp (-A) / B ^ A := by
  rw [Real.rpow_def_of_pos hB, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

/-- The strict power inequality implies both positivity and nonvanishing of the
logarithmic form. -/
theorem logGap_pos_of_pow {k S : ℕ} (hpow : 3 ^ S < 2 ^ k) : 0 < logGap k S := by
  have hpowR : ((3 ^ S : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hpow
  have hlog := Real.log_lt_log (by positivity) hpowR
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  exact sub_pos.mpr hlog

/-- If `r * S ≤ k`, an `S^-κ` lower bound yields an `k^-κ` lower bound with
constant multiplied by `r^κ`. -/
theorem renormalize_oddCount {a κ r k S g : ℝ}
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hk : 0 < k) (hS : 0 < S)
    (hratio : r * S ≤ k) (hg : a / S ^ κ ≤ g) :
    a * r ^ κ / k ^ κ ≤ g := by
  have hrk : r ≤ k / S := (le_div_iff₀ hS).2 hratio
  have hp := Real.rpow_le_rpow hr hrk hκ
  rw [Real.div_rpow hk.le hS.le] at hp
  have hkpow : 0 < k ^ κ := Real.rpow_pos_of_pos hk κ
  have hSpow : 0 < S ^ κ := Real.rpow_pos_of_pos hS κ
  calc
    a * r ^ κ / k ^ κ = (a / k ^ κ) * r ^ κ := by ring
    _ ≤ (a / k ^ κ) * (k ^ κ / S ^ κ) := by
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ = a / S ^ κ := by
      field_simp [ne_of_gt hkpow, ne_of_gt hSpow]
    _ ≤ g := hg

/-- An exponential lower bound with parameter `A` gives exactly the requested
polynomial tail with `c = exp (-A)` and `κ = A`. No finite exceptional set is
handled by this theorem. -/
theorem effectiveTail_of_exponential {A : ℝ} (hA : 0 < A)
    (h : ExponentialTwoLogBound A) (K0 : ℕ) :
    EffectiveBakerLogLinearTail (Real.exp (-A)) A K0 := by
  refine ⟨Real.exp_pos _, hA, ?_⟩
  intro k S _hk0 hS hSk hpow
  have hk : 0 < k := by omega
  have hSpos : 0 < S := by omega
  have hgap : 0 < logGap k S := logGap_pos_of_pow hpow
  have hlow := h k S hk hSpos (ne_of_gt hgap)
  rw [abs_of_pos hgap, max_eq_left hSk] at hlow
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [exp_neg_mul_one_add_log A (k : ℝ) hkR] at hlow
  exact hlow.le

/-- The explicit two-logarithm specialization recorded in the current Tau Ceti
roadmap has `A = 800000000`. The argument `h` remains an external input. -/
theorem effectiveTail_of_matveev_eight_eight
    (h : ExponentialTwoLogBound 800000000) (K0 : ℕ) :
    EffectiveBakerLogLinearTail (Real.exp (-800000000)) 800000000 K0 :=
  effectiveTail_of_exponential (by norm_num) h K0

/-- An odd-count lower bound also gives a `k`-normalized tail. The sign
`3^S < 2^k` supplies the necessary lower ratio `k/S > log 3 / log 2`. -/
theorem effectiveTail_of_oddCount {a κ : ℝ}
    (h : OddCountPolynomialBound a κ) (K0 : ℕ) :
    EffectiveBakerLogLinearTail
      (a * (Real.log 3 / Real.log 2) ^ κ) κ K0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hratio_pos : 0 < Real.log 3 / Real.log 2 := div_pos hlog3 hlog2
  refine ⟨mul_pos h.1 (Real.rpow_pos_of_pos hratio_pos κ), h.2.1, ?_⟩
  intro k S _hk0 hS hSk hpow
  have hk : 0 < k := by omega
  have hSpos : 0 < S := by omega
  have hgap : 0 < logGap k S := logGap_pos_of_pow hpow
  have hlow := h.2.2 k S hk hSpos (ne_of_gt hgap)
  rw [abs_of_pos hgap] at hlow
  have hratio : (Real.log 3 / Real.log 2) * (S : ℝ) ≤ (k : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog2]
    have hgap' : (S : ℝ) * Real.log 3 < (k : ℝ) * Real.log 2 :=
      sub_pos.mp hgap
    nlinarith
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hSpos
  exact renormalize_oddCount h.1.le h.2.1.le hratio_pos.le hkR hSR
    hratio hlow.le

/-- The constants in Simons--de Weger's application of Rhin obey the exact
normalization identity `exp (-κρ) * (exp ρ)^κ = 1`. -/
theorem rhin_normalizing_constant :
    Real.exp (-(133 / 10 : ℝ) * (46057 / 100000 : ℝ)) *
      (Real.exp (46057 / 100000 : ℝ)) ^ (133 / 10 : ℝ) = 1 := by
  rw [← Real.exp_mul, ← Real.exp_add]
  have hz : -(133 / 10 : ℝ) * (46057 / 100000 : ℝ) +
      (46057 / 100000 : ℝ) * (133 / 10 : ℝ) = 0 := by ring
  rw [hz, Real.exp_zero]

/-- The additional same-witness comparison which is not supplied by a lower
bound for a linear form. `Admissible` should be actual nontrivial cycle data;
`Upper` must bound the logarithmic gap of that same data from above. -/
def SameWitnessComparison (c κ : ℝ)
    (Admissible : ℕ → ℕ → ℕ → Prop) (Upper : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ n k S, Admissible n k S → Upper n k S ≤ c / (k : ℝ) ^ κ

/-- The strict linear upper envelope derived from the sharp correction bound
for `n ≥ 3`. The unused starting-point argument is intentional: this envelope
depends only on `k,S`. -/
def SharpLinearUpper (_n k S : ℕ) : ℝ :=
  ((2 : ℝ) ^ (k - S) - 1) / 4

/-- Minimal sufficient additional comparison when the sharp correction bound
is used in its strict linear form. It must be restricted to, and proved for,
the same actual cycle data as the lower and upper gap estimates. -/
def SharpCorrectionComparison (c κ : ℝ)
    (Admissible : ℕ → ℕ → ℕ → Prop) : Prop :=
  SameWitnessComparison c κ Admissible SharpLinearUpper

/-- A polynomial lower bound and a strict upper bound exclude an admissible
witness only after the explicit reverse comparison is supplied. -/
theorem no_gap_of_sameWitnessComparison {c κ : ℝ}
    {Admissible : ℕ → ℕ → ℕ → Prop} {Upper : ℕ → ℕ → ℕ → ℝ}
    (hlower : ∀ n k S, Admissible n k S → c / (k : ℝ) ^ κ ≤ logGap k S)
    (hupper : ∀ n k S, Admissible n k S → logGap k S < Upper n k S)
    (hcompare : SameWitnessComparison c κ Admissible Upper)
    {n k S : ℕ} (hadmissible : Admissible n k S) : False := by
  have hlo := hlower n k S hadmissible
  have hup := hupper n k S hadmissible
  have hcmp := hcompare n k S hadmissible
  linarith


end
end CollatzLevel7BakerRhinAudit

namespace CollatzPenultimateBridge

open Filter

/-- The public name for the logarithmic cycle form. -/
noncomputable abbrev cycleLogForm (k S : ℕ) : ℝ :=
  CollatzLevel7SharpDelta.logDelta k S

/-- [P] Sharp height-free logarithmic bound from the exact cycle equation and
correction inequality. -/
theorem cycleLogForm_le_sharp_upper {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    cycleLogForm k S ≤ Real.log (((2 : ℝ) ^ (k - S) + 3) / 4) :=
  CollatzLevel7SharpDelta.logDelta_le_log_two_pow_add_three_div_four
    hn hpow heq hcorr

/-- [P] Strict linear form of the same bound. -/
theorem cycleLogForm_lt_sharp_linear {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    cycleLogForm k S < ((2 : ℝ) ^ (k - S) - 1) / 4 :=
  CollatzLevel7SharpDelta.logDelta_lt_two_pow_sub_one_div_four hn hpow heq hcorr

/-- The autonomous maps are equal by their defining equations. -/
theorem carry_acceleratedStep_eq :
    CollatzLevel7Carry.acceleratedStep = CollatzPenultimateBit.acceleratedStep := by
  funext n
  simp [CollatzLevel7Carry.acceleratedStep, CollatzPenultimateBit.acceleratedStep]

/-- Pointwise equality of the two autonomous orbit implementations. -/
theorem carry_acceleratedOrbit_eq (n k : ℕ) :
    CollatzLevel7Carry.acceleratedOrbit n k = CollatzPenultimateBit.acceleratedOrbit n k := by
  unfold CollatzLevel7Carry.acceleratedOrbit CollatzPenultimateBit.acceleratedOrbit
  rw [carry_acceleratedStep_eq]

/-- Equality of the odd-count recursions, by induction on the prefix length. -/
theorem carry_cycleOdds_eq (n k : ℕ) :
    CollatzLevel7Carry.cycleOdds n k = CollatzPenultimateBit.cycleOdds n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [CollatzLevel7Carry.cycleOdds, CollatzPenultimateBit.cycleOdds, ih,
        carry_acceleratedOrbit_eq]

/-- The autonomous bit proof discharges the exact block-bound hypothesis used
by the Carry component. -/
theorem carry_blockBitBound {n : ℕ} (hn : 0 < n) :
    CollatzLevel7Carry.BlockBitBound n := by
  intro k
  rw [carry_acceleratedOrbit_eq, carry_cycleOdds_eq]
  exact CollatzPenultimateBit.size_orbit_add_k_le hn k

/-- The exact balance, including odd nonoverflows, is likewise available for
the Carry orbit without importing Level 6. -/
theorem carry_size_orbit_balance {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (CollatzLevel7Carry.acceleratedOrbit n k) + k +
        CollatzPenultimateBit.oddNonoverflows n k =
      Nat.size n + 2 * CollatzLevel7Carry.cycleOdds n k := by
  rw [carry_acceleratedOrbit_eq, carry_cycleOdds_eq]
  exact CollatzPenultimateBit.size_orbit_balance hn k

/-- Equality between the architecture and finite-kernel step functions. -/
theorem finite_acceleratedStep_eq :
    acceleratedStep = CollatzLevel7FiniteKernel.acceleratedStep := by
  funext n
  simp [acceleratedStep, CollatzLevel7FiniteKernel.acceleratedStep]

/-- Pointwise equality between the architecture and finite-kernel orbits. -/
theorem finite_acceleratedOrbit_eq (n k : ℕ) :
    acceleratedOrbit n k = CollatzLevel7FiniteKernel.acceleratedOrbit n k := by
  unfold acceleratedOrbit CollatzLevel7FiniteKernel.acceleratedOrbit
  rw [finite_acceleratedStep_eq]

/-- [P] The finite actual-orbit certificate discharges the finite exclusion at
`K0 = 19`; no numerical Baker lower bound is inhabited here. -/
theorem finitePositiveCycleExclusion_19 : FinitePositiveCycleExclusion 19 := by
  intro n k hn hk hk19 hcycle
  apply CollatzLevel7FiniteKernel.eq_one_or_two_of_cycle_of_period_le_19 hn hk hk19
  rw [← finite_acceleratedOrbit_eq]
  exact hcycle

/-- The two-field package gives positive-cycle exclusion, but the proof goes
through Carry -> Level 8 -> cycles, not through the numerical Baker field. -/
theorem onlyTrivialPositiveCycles_of_penultimate {K0 : ℕ} {c kappa : ℝ}
    (h : PenultimateCollatzBridge K0 c kappa) :
    OnlyTrivialPositiveCycles acceleratedStep :=
  onlyTrivialPositiveCycles_of_level8 (level7_penultimate_implies_level8 h)

/-- Exact dependency audit: the requested two-field package is equivalent to
having the numerical Baker package together with the full Level 8 conclusion.
Thus Carry is not an independently weaker penultimate assumption. -/
theorem penultimateCollatzBridge_iff {K0 : ℕ} {c kappa : ℝ} :
    PenultimateCollatzBridge K0 c kappa ↔
      EffectiveBakerLogLinearBound K0 c kappa ∧ Level8_CompleteCollatzConjecture := by
  constructor
  · intro h
    exact ⟨h.baker_cycle_exclusion, level7_penultimate_implies_level8 h⟩
  · intro h
    exact ⟨h.1, carry_of_level8 h.2⟩

/-- Upper accelerated odd-parity Cesàro frequency below `log 2 / log 3`.
This is an input to the legacy Lyapunov fields, not a theorem supplied by
Carry or Baker. -/
noncomputable def cesaroMean (n N : ℕ) : ℝ :=
  (CollatzPenultimateBit.cycleOdds n N : ℝ) / (N : ℝ)

noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

def HasOddFrequencyLimSupBelow (n : ℕ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < thetaCrit

/-- Exact absence of overflow at every odd step of one orbit. -/
def NoOddOverflowOrbit (n : ℕ) : Prop :=
  ∀ j : ℕ, acceleratedOrbit n j % 2 = 1 →
    3 * acceleratedOrbit n j + 1 < 2 ^ (Nat.size (acceleratedOrbit n j) + 1)

/-- A ratio arising from an actual closed accelerated-orbit period. -/
def ClosedPeriodRatio (n k S : ℕ) : Prop :=
  0 < k ∧ acceleratedOrbit n k = n ∧ S = CollatzPenultimateBit.cycleOdds n k

/-- Membership of a natural ratio with positive denominator among the
convergents of `log 2 / log 3`. The guard excludes the total-division collapse
`S / 0 = 0` in `ℚ`. -/
def IsLogTwoDivLogThreeConvergent (S k : ℕ) : Prop :=
  0 < k ∧ ∃ j : ℕ, (GenContFract.of thetaCrit).convs j =
    (((S : ℚ) / (k : ℚ) : ℚ) : ℝ)

/-- Some actual closed period has a convergent odd-count ratio. -/
def ConvergentPeriodicPoint (n : ℕ) : Prop :=
  ∃ k S : ℕ, ClosedPeriodRatio n k S ∧ IsLogTwoDivLogThreeConvergent S k

/-- Small height is a forward orbit-value bound, not a period bound. -/
def SmallHeightPeriodicPoint (H n : ℕ) : Prop :=
  PositivePeriodicPoint acceleratedStep n ∧ ∃ j : ℕ, acceleratedOrbit n j ≤ H

/-- The three legacy cycle obligations, kept separate. The positive cutoff
prevents the vacuous case `H = 0`, where no positive orbit can realize the
small-height premise. -/
def SmallHeightResidualCycleExclusion (H : ℕ) : Prop :=
  0 < H ∧ ∀ n : ℕ, SmallHeightPeriodicPoint H n → n = 1 ∨ n = 2

def ConvergentCycleExclusion (H : ℕ) : Prop :=
  ∀ n : ℕ, PositivePeriodicPoint acceleratedStep n →
    ¬ SmallHeightPeriodicPoint H n → ConvergentPeriodicPoint n → n = 1 ∨ n = 2

def NonconvergentResidualCycleExclusion (H : ℕ) : Prop :=
  ∀ n : ℕ, PositivePeriodicPoint acceleratedStep n →
    ¬ SmallHeightPeriodicPoint H n → ¬ ConvergentPeriodicPoint n → n = 1 ∨ n = 2

/-- The five legacy cycle/Lyapunov obligations, flattened explicitly.  These
are obligations of the old Level 7 bridge, not five fields of the Level 6
finite-prefix input. -/
structure LegacyCycleLyapunovObligations (H : ℕ) : Prop where
  smallHeight : SmallHeightResidualCycleExclusion H
  convergent : ConvergentCycleExclusion H
  nonconvergent : NonconvergentResidualCycleExclusion H
  nonoverflow_descent : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n →
    NoOddOverflowOrbit n → ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n
  overflow_descent : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n →
    ¬ NoOddOverflowOrbit n → ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

/-- [C] The two-field package absorbs all five legacy obligations at a positive
cutoff `H`. The three cycle fields follow from Carry -> Level 8 -> only trivial
cycles. Both descent fields follow directly from Carry; their frequency and
overflow premises can be ignored. The numerical Baker field is not needed for
this construction. -/
theorem legacyObligations_of_penultimate {K0 : ℕ} {c kappa : ℝ} {H : ℕ}
    (h : PenultimateCollatzBridge K0 c kappa) (hH : 0 < H) :
    LegacyCycleLyapunovObligations H := by
  have h8 := level7_penultimate_implies_level8 h
  have hcycles := onlyTrivialPositiveCycles_of_level8 h8
  have hdescent := strictDescent_of_carryOverflowNonPersistence h.carry_descent
  refine {
    smallHeight := ?_
    convergent := ?_
    nonconvergent := ?_
    nonoverflow_descent := ?_
    overflow_descent := ?_ }
  · exact ⟨hH, fun n hn => hcycles n hn.1⟩
  · intro n hn _ _
    exact hcycles n hn
  · intro n hn _ _
    exact hcycles n hn
  · intro n hn _ _
    obtain ⟨N, hN, hdrop⟩ := hdescent n hn
    exact ⟨N, by omega, hdrop⟩
  · intro n hn _ _
    obtain ⟨N, hN, hdrop⟩ := hdescent n hn
    exact ⟨N, by omega, hdrop⟩

end CollatzPenultimateBridge

/-!
# Exact equivalence of standard and accelerated Collatz statements

An even accelerated step is one standard step.  An odd accelerated step is a
pair of standard steps.  For the converse, `StandardView` records whether a
standard trajectory is on an accelerated state or in the intermediate state
immediately after an odd standard step.  Positivity is used only in the final
statement domains, not to justify the orbit identities.
-/

namespace CollatzMaster


/-- The classical Collatz map, with no acceleration of odd steps. -/
def standardStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Terras accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Standard orbit, based at time zero. -/
def standardOrbit (n m : ℕ) : ℕ := standardStep^[m] n

/-- Accelerated orbit, based at time zero. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem standardOrbit_zero (n : ℕ) : standardOrbit n 0 = n := rfl

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem standardOrbit_succ (n m : ℕ) :
    standardOrbit n (m + 1) = standardStep (standardOrbit n m) := by
  exact Function.iterate_succ_apply' standardStep m n

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Every accelerated state occurs in the standard trajectory. -/
theorem exists_standard_orbit_eq_accelerated (n k : ℕ) :
    ∃ m : ℕ, standardOrbit n m = acceleratedOrbit n k := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      by_cases heven : acceleratedOrbit n k % 2 = 0
      · refine ⟨m + 1, ?_⟩
        rw [standardOrbit_succ, hm, acceleratedOrbit_succ]
        simp [standardStep, acceleratedStep, heven]
      · have hodd : acceleratedOrbit n k % 2 = 1 := by omega
        have h3even : (3 * acceleratedOrbit n k + 1) % 2 = 0 := by omega
        refine ⟨m + 2, ?_⟩
        rw [show m + 2 = (m + 1) + 1 by omega]
        rw [standardOrbit_succ, standardOrbit_succ, hm, acceleratedOrbit_succ]
        simp [standardStep, acceleratedStep, hodd, h3even]

/-- A standard state is either an accelerated state or the intermediate state
just after an odd standard step.  The parity premise in the second branch is
essential: it makes the following standard step a halving. -/
def StandardView (n m k : ℕ) : Prop :=
  standardOrbit n m = acceleratedOrbit n k ∨
    (acceleratedOrbit n k % 2 = 1 ∧
      standardOrbit n m = 3 * acceleratedOrbit n k + 1)

/-- The two-state view holds at every standard time. -/
theorem exists_standardView (n m : ℕ) : ∃ k : ℕ, StandardView n m k := by
  induction m with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      rcases hk with hk | hk
      · by_cases heven : acceleratedOrbit n k % 2 = 0
        · refine ⟨k + 1, Or.inl ?_⟩
          rw [standardOrbit_succ, hk, acceleratedOrbit_succ]
          simp [standardStep, acceleratedStep, heven]
        · have hodd : acceleratedOrbit n k % 2 = 1 := by omega
          refine ⟨k, Or.inr ⟨hodd, ?_⟩⟩
          rw [standardOrbit_succ, hk]
          simp [standardStep, hodd]
      · rcases hk with ⟨hodd, hk⟩
        refine ⟨k + 1, Or.inl ?_⟩
        have h3even : (3 * acceleratedOrbit n k + 1) % 2 = 0 := by omega
        rw [standardOrbit_succ, acceleratedOrbit_succ, hk]
        simp [standardStep, acceleratedStep, hodd, h3even]

/-- If a standard trajectory reaches one, the accelerated trajectory reaches
one too.  The intermediate branch is impossible by natural arithmetic. -/
theorem exists_accelerated_orbit_eq_one_of_standard {n m : ℕ}
    (hm : standardOrbit n m = 1) : ∃ k : ℕ, acceleratedOrbit n k = 1 := by
  obtain ⟨k, hk | hk⟩ := exists_standardView n m
  · exact ⟨k, hk.symm.trans hm⟩
  · rw [hk.2] at hm
    omega

/-- Canonical accelerated statement. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Canonical standard statement. -/
def StandardCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, standardStep^[m] n = 1

/-- Exact ZFC equivalence of the two formulations. -/
theorem acceleratedCollatz_iff_standardCollatz :
    AcceleratedCollatzConjecture ↔ StandardCollatzConjecture := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    obtain ⟨m, hm⟩ := exists_standard_orbit_eq_accelerated n k
    exact ⟨m, hm.trans hk⟩
  · intro h n hn
    obtain ⟨m, hm⟩ := h n hn
    exact exists_accelerated_orbit_eq_one_of_standard hm

/-- Off-by-one anchors: three takes seven standard steps and five accelerated
steps to reach one. -/
theorem orbit_three_anchor :
    standardOrbit 3 7 = 1 ∧ acceleratedOrbit 3 5 = 1 := by
  decide

/-- The trivial cycle takes three standard steps and two accelerated steps. -/
theorem orbit_one_two_anchor :
    standardOrbit 1 3 = 1 ∧ acceleratedOrbit 1 2 = 1 := by
  decide

end CollatzMaster

/-!
# Master structural equivalences for the accelerated Collatz statement

The proofs are autonomous.  Carry is equivalent to reaching one by strong
induction.  Boundedness and trivial positive cycles are equivalent by finite
repetition in one direction and by the trivial tail in the other.
`BoxPointwise` is the explicit positive-pointwise predicate used in Level 3/4.
-/

namespace CollatzMaster

open Function



/-- One natural-valued deterministic orbit has a uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- The orbit reaches `1` at some finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- A positive point with some positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x

/-- Every positive periodic point is one of the two trivial-cycle values. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Actual numerical descent at a strictly positive time. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- Alias of the canonical accelerated statement. -/
abbrev Level8_CompleteCollatzConjecture : Prop := AcceleratedCollatzConjecture

def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
      acceleratedOrbit n k < n)

theorem lt_of_size_lt {x n : ℕ} (h : Nat.size x < Nat.size n) : x < n := by
  by_contra hnot
  have hnx : n ≤ x := by omega
  have hs := Nat.size_le_size hnx
  omega

/-- The size alternative in carry non-persistence can be strengthened to
actual numerical descent. -/
theorem strictDescent_of_carryOverflowNonPersistence
    (hcarry : CarryOverflowNonPersistence) : StrictDescent acceleratedStep := by
  intro n hn
  by_cases hn2 : n = 2
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    norm_num [acceleratedOrbit, acceleratedStep]
  have hn3 : 3 ≤ n := by omega
  obtain ⟨k, hk, hsize | hvalue⟩ := hcarry n hn3
  · exact ⟨k, by omega, lt_of_size_lt hsize⟩
  · exact ⟨k, by omega, hvalue⟩

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- Positive accelerated inputs remain positive. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Every accelerated iterate of a positive input is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
  0 < acceleratedOrbit n m := by
  exact iterate_pos (fun _ h => acceleratedStep_pos h) hn m

/-- Positive-time strict descent gives arrival at `1` directly. If a
positive iterate is smaller, strong induction applies to that iterate; the
hitting times concatenate by `Function.iterate_add_apply`. -/
theorem reachesOne_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n) (hdesc : StrictDescent T) :
    ∀ n : ℕ, 0 < n → ReachesOne T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      have hnlt : 1 < n := by omega
      obtain ⟨k, _hk, hk⟩ := hdesc n hnlt
      have hkpos : 0 < T^[k] n := iterate_pos hpos hn k
      obtain ⟨l, hl⟩ := ih (T^[k] n) hk hkpos
      refine ⟨l + k, ?_⟩
      rw [Function.iterate_add_apply, hl]

/-- Carry non-persistence alone therefore implies the requested Level 8
statement. The cases `n = 1` and `n = 2` are handled respectively by the
induction base and `strictDescent_of_carryOverflowNonPersistence`. -/
theorem level8_of_carry (hcarry : CarryOverflowNonPersistence) :
    Level8_CompleteCollatzConjecture := by
  intro n hn
  exact reachesOne_of_strictDescent acceleratedStep
    (fun _ hm => acceleratedStep_pos hm)
    (strictDescent_of_carryOverflowNonPersistence hcarry) n (by omega)

/-- Conversely, Level 8 supplies carry non-persistence: for `n ≥ 3`, the
hitting time of `1` is positive and is a strict-descent witness. -/
theorem carry_of_level8 (hconv : Level8_CompleteCollatzConjecture) :
    CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨k, hk⟩ := hconv n (by omega)
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  exact ⟨k, hkpos, Or.inr (by rw [hk]; omega)⟩

/-- Thus the second open field is exactly as strong as the complete positive
Collatz conclusion, not a proved asymptotic or density weakening of it. -/
theorem carry_iff_level8 :
    CarryOverflowNonPersistence ↔ Level8_CompleteCollatzConjecture :=
  ⟨level8_of_carry, carry_of_level8⟩

/-- Boundedness gives an ordered repetition in a deterministic orbit. -/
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

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Reaching a point with bounded orbit bounds the whole orbit, including its
finite prefix. -/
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

/-- Reaching `1` is sufficient for accelerated-orbit boundedness. -/
theorem boundedOrbit_of_reachesOne {n : ℕ}
    (h : ReachesOne acceleratedStep n) : BoundedOrbit acceleratedStep n :=
  boundedOrbit_of_reaches_bounded h accelerated_one_bounded

/-- Well-founded positive-time descent gives boundedness. -/
theorem boundedOrbit_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1) (hdesc : StrictDescent T) :
    EveryPositiveOrbitBounded T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        rw [hdecomp, Function.iterate_add_apply]
        exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Carry non-persistence gives boundedness of every positive orbit. -/
theorem everyPositiveOrbitBounded_of_carry
    (hcarry : CarryOverflowNonPersistence) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded
    (strictDescent_of_carryOverflowNonPersistence hcarry)

/-- Boundedness and positive-cycle exclusion force a positive orbit to reach
`1`. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  rcases hcycles (T^[i] n) ⟨hi, p, hp, hper⟩ with hone | htwo'
  · exact ⟨i, hone⟩
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', htwo']
    exact htwo

/-- With carry and full positive-cycle exclusion, Level 8 follows. -/
theorem level8_of_carry_and_cycles (hcarry : CarryOverflowNonPersistence)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    Level8_CompleteCollatzConjecture := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) (by omega)
    (everyPositiveOrbitBounded_of_carry hcarry n (by omega))
    hcycles acceleratedStep_two

/-- Every forward value in the accelerated orbit of `1` is `1` or `2`. -/
theorem accelerated_orbit_one_eq_one_or_two (k : ℕ) :
    acceleratedStep^[k] 1 = 1 ∨ acceleratedStep^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hone | htwo
      · rw [hone, acceleratedStep_one]
        exact Or.inr rfl
      · rw [htwo, acceleratedStep_two]
        exact Or.inl rfl

/-- Conversely, Level 8 itself implies full positive-cycle exclusion. -/
theorem onlyTrivialPositiveCycles_of_level8
    (hconv : Level8_CompleteCollatzConjecture) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  obtain ⟨k, hk⟩ := hconv x hx.1
  obtain ⟨p, hp, hper⟩ := hx.2
  have hkp : k ≤ (k + 1) * p := by
    calc
      k = k * 1 := by simp
      _ ≤ k * p := Nat.mul_le_mul_left k hp
      _ ≤ (k + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hmul : acceleratedStep^[(k + 1) * p] x = x := by
    have hmod := Function.IsPeriodicPt.iterate_mod_apply
      (show Function.IsPeriodicPt acceleratedStep p x from hper) ((k + 1) * p)
    simpa using hmod.symm
  have hxiter : acceleratedStep^[(k + 1) * p - k] 1 = x := by
    calc
      acceleratedStep^[(k + 1) * p - k] 1 =
          acceleratedStep^[(k + 1) * p - k] (acceleratedStep^[k] x) :=
        congrArg (acceleratedStep^[(k + 1) * p - k]) hk.symm
      _ = acceleratedStep^[((k + 1) * p - k) + k] x :=
        (Function.iterate_add_apply acceleratedStep ((k + 1) * p - k) k x).symm
      _ = acceleratedStep^[(k + 1) * p] x := by
        rw [show ((k + 1) * p - k) + k = (k + 1) * p by omega]
      _ = x := hmul
  have hmem := accelerated_orbit_one_eq_one_or_two ((k + 1) * p - k)
  rw [hxiter] at hmem
  exact hmem

/-- Level 8 always implies positive-cycle exclusion. Together with the direct
converse from carry, this gives the following (redundant) equivalence. -/
theorem level8_iff_cycles_of_carry (hcarry : CarryOverflowNonPersistence) :
    Level8_CompleteCollatzConjecture ↔ OnlyTrivialPositiveCycles acceleratedStep := by
  constructor
  · exact onlyTrivialPositiveCycles_of_level8
  · exact level8_of_carry_and_cycles hcarry

/-- Every positive accelerated orbit is bounded. -/
abbrev GlobalOrbitBounded : Prop := EveryPositiveOrbitBounded acceleratedStep

/-- Positive-pointwise predicate used in the preceding hierarchy. -/
def BoxPointwise (P : ℕ → Prop) : Prop := ∀ n : ℕ, 0 < n → P n

/-- The four canonical formulations are all equivalent in ZFC. -/
theorem collatz_master_equivalences :
    (AcceleratedCollatzConjecture ↔ CarryOverflowNonPersistence) ∧
      (AcceleratedCollatzConjecture ↔
        GlobalOrbitBounded ∧ OnlyTrivialPositiveCycles acceleratedStep) ∧
      (AcceleratedCollatzConjecture ↔
        BoxPointwise (fun n => ∃ m, acceleratedOrbit n m = 1)) := by
  refine ⟨carry_iff_level8.symm, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨fun n hn => boundedOrbit_of_reachesOne (h n (by omega)),
        onlyTrivialPositiveCycles_of_level8 h⟩
    · rintro ⟨hbounded, hcycles⟩ n hn
      exact reachesOne_of_boundedOrbit
        (fun _ hm => acceleratedStep_pos hm) (by omega)
        (hbounded n (by omega)) hcycles acceleratedStep_two
  · constructor
    · intro h n hn
      exact h n (by omega)
    · intro h n hn
      exact h n (by omega)

end CollatzMaster

open Filter Function

/- Merge audit: proved finite/S=1 arithmetic followed by the unique frontier declarations. -/

/-!
# Autonomous finite arithmetic for the Level 8 master architecture

This file keeps three different strengths separate:

* an affine correction bound `n ≤ 572` for period at most `19`;
* an ordinary-`decide` certificate for the *actual* accelerated orbit on the
  resulting finite rectangle;
* the exact zero-odd and one-odd (`S = 1`) classifications for actual closed
  orbits, including both trivial-cycle representatives.

The finite conclusion excludes nontrivial positive cycles only when their
return time is between one and nineteen.  The `S = 1` conclusion concerns only
its stated odd-count case.  Neither is a proof of `OnlyTrivialPositiveCycles`
or of the Collatz conjecture.  Explicit affine countermodels show why the
arithmetic bound alone cannot replace the actual-orbit certificate.  No
external decision procedure or project-level import is used.
-/


namespace CollatzMasterArchitecture

/-- The Terras--Lagarias accelerated map, exactly as in Levels 3 and 6. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Number of odd terms before time `k`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

/-- Böhm--Sontacchi additive correction; there is no truncated subtraction. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if acceleratedOrbit n k % 2 = 0 then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleOdds_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  simp [cycleOdds, h]

theorem cycleOdds_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]

theorem cycleCorrection_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleCorrection n (k + 1) = cycleCorrection n k := by
  simp [cycleCorrection, h]

theorem cycleCorrection_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleCorrection n (k + 1) = 3 * cycleCorrection n k + 2 ^ k := by
  simp [cycleCorrection, h]

/-- The exact affine orbit identity, proved directly in `ℕ`. -/
theorem two_pow_mul_orbit_eq_three_pow_mul_add_correction (n : ℕ) :
    ∀ k : ℕ, 2 ^ k * acceleratedOrbit n k =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · have hstep : 2 * acceleratedStep (acceleratedOrbit n k) =
            acceleratedOrbit n k := by
          simp only [acceleratedStep, h, ↓reduceIte]
          omega
        rw [acceleratedOrbit_succ, cycleOdds_succ_of_even h,
          cycleCorrection_succ_of_even h]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * acceleratedOrbit n k := by rw [hstep]
          _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := ih
      · have hstep : 2 * acceleratedStep (acceleratedOrbit n k) =
            3 * acceleratedOrbit n k + 1 := by
          simp only [acceleratedStep, h, ↓reduceIte]
          omega
        rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd h,
          cycleCorrection_succ_of_odd h]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by
            rw [pow_succ]
            linear_combination (2 ^ k) * hstep
          _ = 3 * (3 ^ cycleOdds n k * n + cycleCorrection n k) + 2 ^ k := by
            rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
              (3 * cycleCorrection n k + 2 ^ k) := by ring

/-- The additive equation attached to an actual closed orbit. -/
theorem cycle_eq_add {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    2 ^ k * n = 3 ^ cycleOdds n k * n + cycleCorrection n k := by
  simpa [hcycle] using two_pow_mul_orbit_eq_three_pow_mul_add_correction n k

/-- There are at most `k` odd steps before time `k`. -/
theorem cycleOdds_le (n : ℕ) (k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h]
        exact ih.trans (Nat.le_succ k)
      · rw [cycleOdds_succ_of_odd h]
        exact Nat.succ_le_succ ih

/-- If a prefix has no odd steps, its correction vanishes. -/
theorem cycleCorrection_eq_zero_of_cycleOdds_eq_zero {n k : ℕ}
    (hS : cycleOdds n k = 0) : cycleCorrection n k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleCorrection_succ_of_even h]
        apply ih
        simpa [cycleOdds_succ_of_even h] using hS
      · rw [cycleOdds_succ_of_odd h] at hS
        omega

/-- Exactly one odd step at time `i` makes the actual-orbit correction exactly
`2 ^ i`.  This is the trajectory form of the Level 3 parity-word lemma. -/
theorem exists_correction_eq_two_pow_of_cycleOdds_eq_one (n : ℕ) :
    ∀ k : ℕ, cycleOdds n k = 1 →
      ∃ i : ℕ, i < k ∧ acceleratedOrbit n i % 2 ≠ 0 ∧
        cycleCorrection n k = 2 ^ i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      intro hcount
      by_cases h : acceleratedOrbit n k % 2 = 0
      · have hprev : cycleOdds n k = 1 := by
          simpa [cycleOdds_succ_of_even h] using hcount
        obtain ⟨i, hi, hodd, hcorr⟩ := ih hprev
        refine ⟨i, Nat.lt_succ_of_lt hi, hodd, ?_⟩
        rw [cycleCorrection_succ_of_even h]
        exact hcorr
      · have hprev : cycleOdds n k = 0 := by
          rw [cycleOdds_succ_of_odd h] at hcount
          omega
        refine ⟨k, Nat.lt_succ_self k, h, ?_⟩
        rw [cycleCorrection_succ_of_odd h,
          cycleCorrection_eq_zero_of_cycleOdds_eq_zero hprev]
        simp

/-- The Diophantine heart of the `S = 1` case.  Both points of the accelerated
`trivial` cycle occur: starting at `1` gives `(n,k,i) = (1,2,0)`, while starting
at `2` gives `(2,2,1)`.  The proof avoids truncated natural subtraction. -/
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

/-- The first `S = 1` witness is the odd step `1 ↦ 2`. -/
theorem oneOdd_equation_witness_one :
    ((1 : ℕ) : ℤ) * ((2 : ℤ) ^ 2 - 3) = (2 : ℤ) ^ 0 := by
  norm_num

/-- The second `S = 1` witness starts at `2`; hence `S = 1` does not force
`n = 1` without an odd-start hypothesis. -/
theorem oneOdd_equation_witness_two :
    ((2 : ℕ) : ℤ) * ((2 : ℤ) ^ 2 - 3) = (2 : ℤ) ^ 1 := by
  norm_num

/-- Full correction-based `S = 1` classification for an actual closed
accelerated orbit, including the location of its unique odd step. -/
theorem oneOdd_cycle_classification {n k : ℕ} (hn : 0 < n)
    (hcount : cycleOdds n k = 1) (hcycle : acceleratedOrbit n k = n) :
    ∃ i : ℕ, i < k ∧ acceleratedOrbit n i % 2 ≠ 0 ∧
      ((n = 1 ∧ k = 2 ∧ i = 0) ∨ (n = 2 ∧ k = 2 ∧ i = 1)) := by
  obtain ⟨i, hi, hodd, hcorr⟩ :=
    exists_correction_eq_two_pow_of_cycleOdds_eq_one n k hcount
  have heqZ : (2 : ℤ) ^ k * (n : ℤ) =
      (3 : ℤ) ^ cycleOdds n k * (n : ℤ) + (cycleCorrection n k : ℤ) := by
    exact_mod_cast cycle_eq_add hcycle
  rw [hcount, hcorr] at heqZ
  norm_num only [pow_one] at heqZ
  push_cast at heqZ
  have heq : (n : ℤ) * ((2 : ℤ) ^ k - 3) = (2 : ℤ) ^ i := by
    linear_combination heqZ
  exact ⟨i, hi, hodd, oneOdd_equation_classification hn hi heq⟩

/-- A positive actual cycle with exactly one odd step is based at `1` or `2`. -/
theorem eq_one_or_two_of_cycle_of_cycleOdds_eq_one {n k : ℕ} (hn : 0 < n)
    (hcount : cycleOdds n k = 1) (hcycle : acceleratedOrbit n k = n) :
    n = 1 ∨ n = 2 := by
  obtain ⟨i, _, _, hclass⟩ := oneOdd_cycle_classification hn hcount hcycle
  rcases hclass with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Oddness of the starting value selects the representative `n = 1`. -/
theorem oneOdd_cycle_start_eq_one_of_odd {n k : ℕ} (hn : 0 < n)
    (hnodd : n % 2 = 1) (hcount : cycleOdds n k = 1)
    (hcycle : acceleratedOrbit n k = n) : n = 1 := by
  obtain ⟨i, _, _, hclass⟩ := oneOdd_cycle_classification hn hcount hcycle
  rcases hclass with h | h <;> omega

/-- A positive-period actual cycle cannot have zero odd steps. -/
theorem zeroOdd_no_positive_cycle {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcount : cycleOdds n k = 0) (hcycle : acceleratedOrbit n k = n) : False := by
  have hcorr := cycleCorrection_eq_zero_of_cycleOdds_eq_zero hcount
  have heq := cycle_eq_add hcycle
  rw [hcount, pow_zero, one_mul, hcorr, add_zero] at heq
  have hpow : 1 < 2 ^ k := Nat.one_lt_pow (Nat.ne_of_gt hk) (by norm_num)
  have hlt : n < 2 ^ k * n := by
    simpa using Nat.mul_lt_mul_of_pos_right hpow hn
  omega

/-- Every positive-period actual cycle has a positive odd count. -/
theorem cycleOdds_pos_of_cycle {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) : 0 < cycleOdds n k := by
  by_contra! hS
  exact zeroOdd_no_positive_cycle hn hk (by omega) hcycle

/-- The proved one-odd-step exclusion principle, with no arbitrary-period
assumption beyond the actual closed orbit and `cycleOdds = 1`. -/
def OneOddPositiveCycleExclusion : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → acceleratedOrbit n k = n →
    cycleOdds n k = 1 → n = 1 ∨ n = 2

theorem oneOddPositiveCycleExclusion : OneOddPositiveCycleExclusion := by
  intro n k hn _hk hcycle hcount
  exact eq_one_or_two_of_cycle_of_cycleOdds_eq_one hn hcount hcycle

/-- Sharp subtraction-free scaled correction bound from Level 6. -/
theorem cycleCorrection_scaled_bound (n : ℕ) (k : ℕ) :
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
      3 ^ cycleOdds n k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h, cycleCorrection_succ_of_even h]
        calc
          2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ (k + 1)) ≤
              2 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            nlinarith [Nat.zero_le (2 ^ cycleOdds n k * cycleCorrection n k)]
          _ ≤ 2 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 3 ^ cycleOdds n k * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring
      · rw [cycleOdds_succ_of_odd h, cycleCorrection_succ_of_odd h]
        calc
          2 ^ (cycleOdds n k + 1) *
                (3 * cycleCorrection n k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            ring
          _ ≤ 6 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 6 ih
          _ = 3 ^ (cycleOdds n k + 1) * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring

/-- Abstract affine data.  These hypotheses do not say that `S` and `C` came
from a parity word, much less from the actual Collatz orbit. -/
def AffineCycleData (n k S C : ℕ) : Prop :=
  2 ^ k * n = 3 ^ S * n + C ∧
    2 ^ S * (C + 2 ^ k) ≤ 3 ^ S * 2 ^ k

/-- Finite affine/divisibility arithmetic gives the uniform bound `n ≤ 572`.
The worst case is `k = 16`, `S = 10`; no real logarithm or division is used. -/
theorem affine_cycle_le_572_of_period_le_19 {n k S C : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hk19 : k ≤ 19) (hSk : S ≤ k)
    (hdata : AffineCycleData n k S C) : n ≤ 572 := by
  rcases hdata with ⟨heq, hbound⟩
  have hS19 : S ≤ 19 := hSk.trans hk19
  interval_cases hSval : S <;> interval_cases k <;>
    norm_num at heq hbound ⊢ <;> omega

/-- An actual closed orbit supplies the abstract affine data with its own odd
count and correction. -/
theorem affineCycleData_of_cycle {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    AffineCycleData n k (cycleOdds n k) (cycleCorrection n k) :=
  ⟨cycle_eq_add hcycle, cycleCorrection_scaled_bound n k⟩

/-- Uniform height bound for an actual positive closed orbit of period at most
`19`.  This theorem alone does not exclude any orbit. -/
theorem cycle_le_572_of_period_le_19 {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hk19 : k ≤ 19) (hcycle : acceleratedOrbit n k = n) : n ≤ 572 := by
  exact affine_cycle_le_572_of_period_le_19 hn hk hk19 (cycleOdds_le n k)
    (affineCycleData_of_cycle hcycle)

set_option maxRecDepth 1000000 in
/-- Exhaustive actual-orbit certificate.  The proof is ordinary kernel
`decide`; no external or code-generating decision procedure is used. -/
theorem smallPeriod19_fin_certificate :
    ∀ n : Fin 573, ∀ k : Fin 20,
      3 ≤ n.val → 1 ≤ k.val → acceleratedOrbit n.val k.val ≠ n.val := by
  set_option maxHeartbeats 4000000 in
    decide

/-- Actual-orbit exclusion for every value at least three and every positive
period at most `19`. -/
theorem no_cycle_of_three_le_of_period_le_19 {n k : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hk19 : k ≤ 19) : acceleratedOrbit n k ≠ n := by
  intro hcycle
  have hn572 : n ≤ 572 :=
    cycle_le_572_of_period_le_19 (by omega) (by omega) hk19 hcycle
  have hcert := smallPeriod19_fin_certificate
    (⟨n, by omega⟩ : Fin 573) (⟨k, by omega⟩ : Fin 20) hn hk
  exact hcert hcycle

/-- Both representatives of the trivial accelerated two-cycle survive the
finite exclusion. -/
theorem trivial_cycle_witnesses_preserved :
    (acceleratedOrbit 1 2 = 1 ∧ cycleOdds 1 2 = 1) ∧
      (acceleratedOrbit 2 2 = 2 ∧ cycleOdds 2 2 = 1) := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds]

/-- The only positive points having an accelerated period between one and
`19` are `1` and `2`.  Longer periods are not addressed. -/
theorem eq_one_or_two_of_cycle_of_period_le_19 {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hk19 : k ≤ 19) (hcycle : acceleratedOrbit n k = n) :
    n = 1 ∨ n = 2 := by
  by_cases hn3 : 3 ≤ n
  · exact (no_cycle_of_three_le_of_period_le_19 hn3 hk hk19 hcycle).elim
  · omega

/-- Actual-orbit exclusion for every positive period at most `K0`.
This predicate does not quantify over arbitrary affine equations. -/
def FinitePositiveCycleExclusion (K0 : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → k ≤ K0 →
    acceleratedOrbit n k = n → n = 1 ∨ n = 2

/-- The proved finite exclusion at the exact Level 7 cutoff. -/
theorem finitePositiveCycleExclusion_19 : FinitePositiveCycleExclusion 19 := by
  intro n k hn hk hk19 hcycle
  exact eq_one_or_two_of_cycle_of_period_le_19 hn hk hk19 hcycle

/-- This abstract affine model has `n ≥ 3`, so affine/divisibility checks are
not, by themselves, actual-orbit exclusion. -/
theorem affine_countermodel_3_5_3_15 : AffineCycleData 3 5 3 15 := by
  norm_num [AffineCycleData]

/-- The same numerical parameters do not describe a closed actual orbit. -/
theorem affine_countermodel_actual_orbit : acceleratedOrbit 3 5 = 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep]

/-- The affine countermodel also has the wrong actual odd count and correction. -/
theorem affine_countermodel_actual_parameters :
    cycleOdds 3 5 = 2 ∧ cycleCorrection 3 5 = 5 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds, cycleCorrection]

/-- The affine height bound is attained at the worst parameters `(k,S)=(16,10)`.
This is an abstract arithmetic witness, not an actual closed orbit. -/
theorem affine_bound_sharp_witness : AffineCycleData 572 16 10 3710564 := by
  norm_num [AffineCycleData]

/-- Increasing that witness to `573` violates the scaled correction bound, so
`572` is the exact integer cutoff for the abstract finite arithmetic. -/
theorem affine_bound_sharp_failure : ¬ AffineCycleData 573 16 10 3717051 := by
  norm_num [AffineCycleData]

/-- The denominator-`19` continued-fraction ratio is `12 / 19`. -/
theorem denominator_19_ratio : (12 / 19 : ℚ).den = 19 := by
  norm_num

/-- The denominator-`19` convergent is on the wrong side for a positive
correction: `2^19 < 3^12`.  This is only an integer power check, not the
actual-orbit period-`19` certificate above. -/
theorem denominator_19_ratio_has_negative_gap : 2 ^ 19 < 3 ^ 12 := by
  norm_num

/-- More generally, an actual positive closed orbit of period `19` has at most
`11` odd steps. -/
theorem cycleOdds_le_11_of_period_19 {n : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n 19 = n) : cycleOdds n 19 ≤ 11 := by
  by_contra! h
  have h12 : 12 ≤ cycleOdds n 19 := by omega
  have hpow : 3 ^ 12 ≤ 3 ^ cycleOdds n 19 :=
    Nat.pow_le_pow_right (by norm_num) h12
  have hgap : 2 ^ 19 < 3 ^ cycleOdds n 19 :=
    denominator_19_ratio_has_negative_gap.trans_le hpow
  have hmul : 2 ^ 19 * n < 3 ^ cycleOdds n 19 * n :=
    Nat.mul_lt_mul_of_pos_right hgap hn
  have heq := cycle_eq_add hcycle
  omega

/-- Difference form of the actual closed-orbit equation. -/
theorem cycle_eq_sub {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    (2 ^ k - 3 ^ cycleOdds n k) * n = cycleCorrection n k := by
  have h := cycle_eq_add hcycle
  rw [Nat.sub_mul]
  omega


/-- A prefix with an odd step has strictly positive correction. -/
theorem cycleCorrection_pos_of_cycleOdds_pos {n k : ℕ}
    (hS : 0 < cycleOdds n k) : 0 < cycleCorrection n k := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleCorrection_succ_of_even h]
        apply ih
        simpa [cycleOdds_succ_of_even h] using hS
      · rw [cycleCorrection_succ_of_odd h]
        positivity

/-- Positive actual cycles with an odd step have a strict exponential gap. -/
theorem three_pow_lt_two_pow_of_cycle {n k : ℕ} (_hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    3 ^ cycleOdds n k < 2 ^ k := by
  have hc : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have heq := cycle_eq_sub hcycle
  have hprod : 0 < (2 ^ k - 3 ^ cycleOdds n k) * n := by rwa [heq]
  have hgap : 0 < 2 ^ k - 3 ^ cycleOdds n k := by
    by_contra! hnot
    have hz : 2 ^ k - 3 ^ cycleOdds n k = 0 := by omega
    rw [hz, zero_mul] at hprod
    exact (Nat.lt_irrefl 0) hprod
  omega


/-- Conventional sharp correction bound; `S ≤ k` is discharged internally. -/
theorem cycleCorrection_bound (n : ℕ) (k : ℕ) :
    cycleCorrection n k + 2 ^ k ≤
      3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ cycleOdds n k) _ (by positivity)
  calc
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
        3 ^ cycleOdds n k * 2 ^ k := cycleCorrection_scaled_bound n k
    _ = 2 ^ cycleOdds n k *
        (3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k)) := by
      have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      ring

/-- The two-term logarithmic form attached to exponents `k` and `S`. -/
noncomputable def logGap (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- The strict linear upper envelope from the sharp correction estimate. -/
noncomputable def SharpLinearUpper (_n k S : ℕ) : ℝ :=
  ((2 : ℝ) ^ (k - S) - 1) / 4

/-- A strict power comparison forces the exponent comparison. -/
theorem exponent_lt_of_three_pow_lt_two_pow {k S : ℕ}
    (hpow : 3 ^ S < 2 ^ k) : S < k := by
  by_contra! hks
  have hbase : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
  have hexponent : 3 ^ k ≤ 3 ^ S := Nat.pow_le_pow_right (by omega) hks
  omega

/-- Exact real cast of the Nat-subtraction cycle equation. -/
theorem cycle_equation_real {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C) :
    (n : ℝ) * ((2 : ℝ) ^ k - (3 : ℝ) ^ S) = (C : ℝ) := by
  have heqR : (n : ℝ) * (((2 ^ k - 3 ^ S : ℕ) : ℝ)) = (C : ℝ) := by
    exact_mod_cast heq
  rw [Nat.cast_sub hpow.le] at heqR
  norm_num at heqR ⊢
  exact heqR

/-- Exact real cast of the sharp correction bound. -/
theorem correction_bound_real {k S C : ℕ}
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    (C : ℝ) + (2 : ℝ) ^ k ≤ (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by
  have hcorrR : ((C + 2 ^ k : ℕ) : ℝ) ≤
      ((3 ^ S * 2 ^ (k - S) : ℕ) : ℝ) := by exact_mod_cast hcorr
  norm_num at hcorrR ⊢
  exact hcorrR

/-- Subtraction-free bound on the positive exponential gap. -/
theorem scaled_gap_bound {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    ((n : ℝ) + 1) * ((2 : ℝ) ^ k - (3 : ℝ) ^ S) ≤
      (3 : ℝ) ^ S * ((2 : ℝ) ^ (k - S) - 1) := by
  have heqR := cycle_equation_real hpow heq
  have hcorrR := correction_bound_real hcorr
  nlinarith

/-- Normalized-gap consequence of the sharp correction inequality. -/
theorem normalized_gap_le {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≤
      ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ h3 hn1]
  simpa [mul_comm] using scaled_gap_bound hpow heq hcorr

/-- The logarithmic gap is the logarithm of the power ratio. -/
theorem logGap_eq_log_ratio (k S : ℕ) :
    logGap k S = Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rfl

/-- Strict linear bound obtained from `log (1+x) < x` for positive `x`. -/
theorem logGap_lt_linear {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logGap k S < ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hpowR : (3 : ℝ) ^ S < (2 : ℝ) ^ k := by exact_mod_cast hpow
  have hgap : (0 : ℝ) < ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S :=
    div_pos (sub_pos.mpr hpowR) h3
  have hne : 1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≠ 1 := by
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (by linarith :
    (0 : ℝ) < 1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) hne
  have hratio : ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    field_simp [ne_of_gt h3]
    ring
  have hdelta : logGap k S =
      Real.log (1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) := by
    rw [logGap_eq_log_ratio, hratio]
  have hloglt : Real.log (1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) <
      ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    convert hlog using 1
    ring
  rw [hdelta]
  exact hloglt.trans_le (normalized_gap_le hpow heq hcorr)

/-- The sharp upper bound for `n ≥ 3`, depending only on `k,S`. -/
theorem logGap_lt_sharpLinearUpper {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logGap k S < SharpLinearUpper n k S := by
  have hQ : (1 : ℝ) < (2 : ℝ) ^ (k - S) := by
    have hSk : S < k := exponent_lt_of_three_pow_lt_two_pow hpow
    have hpos : 0 < k - S := Nat.sub_pos_iff_lt.mpr hSk
    exact one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hpos)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold SharpLinearUpper
  apply (logGap_lt_linear hpow heq hcorr).trans_le
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    (by norm_num : (0 : ℝ) < 4)]
  nlinarith



/-- [H] Exact Level 7 numerical Baker bound plus finite exclusions. -/
structure EffectiveBakerLogLinearBound (K0 : ℕ) (c kappa : ℝ) : Prop where
  K0_ge_twelve : 12 ≤ K0
  c_pos : 0 < c
  kappa_pos : 0 < kappa
  log_linear_lower : ∀ k S : ℕ, K0 < k → 1 ≤ S → S ≤ k →
    3 ^ S < 2 ^ k →
      c / (k : ℝ) ^ kappa ≤ logGap k S
  finite_cycle_exclusion : FinitePositiveCycleExclusion K0

/-- [H] The numerical Baker tail without a hidden finite-cycle field. -/
def EffectiveBakerLogLinearTail (c κ : ℝ) (K0 : ℕ) : Prop :=
  0 < c ∧ 0 < κ ∧
    ∀ k S : ℕ, K0 < k → 1 ≤ S → S ≤ k → 3 ^ S < 2 ^ k →
      c / (k : ℝ) ^ κ ≤ logGap k S

/-- Attach a separately proved finite exclusion to a numerical Baker tail. -/
theorem effectiveBakerLogLinearBound_of_tail {K0 : ℕ} {c kappa : ℝ}
    (hK0 : 12 ≤ K0) (hTail : EffectiveBakerLogLinearTail c kappa K0)
    (hfinite : FinitePositiveCycleExclusion K0) :
    EffectiveBakerLogLinearBound K0 c kappa :=
  ⟨hK0, hTail.1, hTail.2.1, hTail.2.2, hfinite⟩

/-- Comparison of lower and upper bounds for the same admissible witness. -/
def SameWitnessComparison (c κ : ℝ)
    (Admissible : ℕ → ℕ → ℕ → Prop) (Upper : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ n k S, Admissible n k S → Upper n k S ≤ c / (k : ℝ) ^ κ

/-- [H] The additional comparison not supplied by Baker's lower bound. -/
def SharpCorrectionComparison (c κ : ℝ)
    (Admissible : ℕ → ℕ → ℕ → Prop) : Prop :=
  SameWitnessComparison c κ Admissible SharpLinearUpper

/-- Actual nontrivial cycles of period greater than the finite cutoff `19`. -/
def NontrivialLargeCycleData (n k S : ℕ) : Prop :=
  3 ≤ n ∧ 19 < k ∧ acceleratedOrbit n k = n ∧ S = cycleOdds n k

/-- A positive point with some positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x

/-- Every positive periodic point is one of the two trivial-cycle values. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Baker and the sharp comparison exclude every actual large-period witness. -/
theorem no_nontrivialLargeCycleData {c kappa : ℝ}
    (hB : EffectiveBakerLogLinearBound 19 c kappa)
    (hcompare : SharpCorrectionComparison c kappa NontrivialLargeCycleData)
    {n k S : ℕ} (hdata : NontrivialLargeCycleData n k S) : False := by
  rcases hdata with ⟨hn, hk, hcycle, hS⟩
  subst S
  have hnpos : 0 < n := by omega
  have hkpos : 0 < k := by omega
  have hSpos : 0 < cycleOdds n k := cycleOdds_pos_of_cycle hnpos hkpos hcycle
  have hpow : 3 ^ cycleOdds n k < 2 ^ k :=
    three_pow_lt_two_pow_of_cycle hnpos hcycle hSpos
  have hlower := hB.log_linear_lower k (cycleOdds n k) hk (by omega)
    (cycleOdds_le n k) hpow
  have heq : n * (2 ^ k - 3 ^ cycleOdds n k) = cycleCorrection n k := by
    rw [mul_comm]
    exact cycle_eq_sub hcycle
  have hupper : logGap k (cycleOdds n k) <
      SharpLinearUpper n k (cycleOdds n k) :=
    logGap_lt_sharpLinearUpper hn hpow heq (cycleCorrection_bound n k)
  have hcmp := hcompare n k (cycleOdds n k) ⟨hn, hk, hcycle, rfl⟩
  linarith

/-- Conditional full positive-cycle exclusion. The finite field is used only
for periods at most `19`; it is never promoted to arbitrary periods. -/
theorem onlyTrivialPositiveCycles_of_baker_and_sharpComparison {c kappa : ℝ}
    (hB : EffectiveBakerLogLinearBound 19 c kappa)
    (hcompare : SharpCorrectionComparison c kappa NontrivialLargeCycleData) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  change acceleratedOrbit x p = x at hper
  by_cases hp19 : p ≤ 19
  · exact hB.finite_cycle_exclusion x p hx.1 hp hp19 hper
  by_cases hx3 : 3 ≤ x
  · exfalso
    exact no_nontrivialLargeCycleData hB hcompare
      ⟨hx3, by omega, hper, rfl⟩
  · have hxpos : 0 < x := hx.1
    omega


/-- Large actual cycle data remaining after the proved one-odd-step case. -/
def ResidualLargeCycleData (n k S : ℕ) : Prop :=
  NontrivialLargeCycleData n k S ∧ S ≠ 1

/-- No residual large cycle survives Baker and its restricted comparison. -/
theorem no_residualLargeCycleData {c kappa : ℝ}
    (hB : EffectiveBakerLogLinearBound 19 c kappa)
    (hcompare : SharpCorrectionComparison c kappa ResidualLargeCycleData)
    {n k S : ℕ} (hdata : ResidualLargeCycleData n k S) : False := by
  rcases hdata.1 with ⟨hn, hk, hcycle, hS⟩
  subst S
  have hnpos : 0 < n := by omega
  have hkpos : 0 < k := by omega
  have hSpos : 0 < cycleOdds n k := cycleOdds_pos_of_cycle hnpos hkpos hcycle
  have hpow : 3 ^ cycleOdds n k < 2 ^ k :=
    three_pow_lt_two_pow_of_cycle hnpos hcycle hSpos
  have hlower := hB.log_linear_lower k (cycleOdds n k) hk (by omega)
    (cycleOdds_le n k) hpow
  have heq : n * (2 ^ k - 3 ^ cycleOdds n k) = cycleCorrection n k := by
    rw [mul_comm]
    exact cycle_eq_sub hcycle
  have hupper : logGap k (cycleOdds n k) <
      SharpLinearUpper n k (cycleOdds n k) :=
    logGap_lt_sharpLinearUpper hn hpow heq (cycleCorrection_bound n k)
  have hcmp := hcompare n k (cycleOdds n k)
    ⟨⟨hn, hk, hcycle, rfl⟩, hdata.2⟩
  linarith

/-- Minimal cycle closure: finite periods, one odd step, and the residual
sharp comparison are handled by three separate arguments. -/
theorem onlyTrivialPositiveCycles_of_baker_residualComparison_and_oneOdd
    {c kappa : ℝ} (hB : EffectiveBakerLogLinearBound 19 c kappa)
    (hcompare : SharpCorrectionComparison c kappa ResidualLargeCycleData)
    (honeOdd : OneOddPositiveCycleExclusion) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  change acceleratedOrbit x p = x at hper
  by_cases hp19 : p ≤ 19
  · exact hB.finite_cycle_exclusion x p hx.1 hp hp19 hper
  by_cases hx3 : 3 ≤ x
  · by_cases hS1 : cycleOdds x p = 1
    · exact honeOdd x p hx.1 hp hper hS1
    · exfalso
      exact no_residualLargeCycleData hB hcompare
        ⟨⟨hx3, by omega, hper, rfl⟩, hS1⟩
  · have hxpos : 0 < x := hx.1
    omega


/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- Number of odd terms among the first `N` accelerated iterates. -/
def oddCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (acceleratedOrbit n k) = true then 1 else 0

/-- Finite Cesàro mean of accelerated-orbit parity. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The logarithmic critical frequency used in Levels 1, 4, and 5. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- Upper accelerated odd-parity Cesàro frequency below `θ`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < θ

/-- [H] Finite-prefix rigidity, exactly as in the preceding levels. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

/-- [H] Low upper frequency to actual positive-time strict descent. -/
def LyapunovDescentHypothesis : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

/-- A natural-valued deterministic orbit has a uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- The accelerated instance used by the master architecture. -/
def GlobalOrbitBounded : Prop := EveryPositiveOrbitBounded acceleratedStep

/-- Actual strict descent at a strictly positive time. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- The orbit reaches `1` at some finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- The canonical accelerated Collatz conclusion. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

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

/-- Positive-time strict descent gives arrival at `1` by strong induction. -/
theorem reachesOne_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n) (hdesc : StrictDescent T) :
    ∀ n : ℕ, 0 < n → ReachesOne T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      have hnlt : 1 < n := by omega
      obtain ⟨k, _hk, hk⟩ := hdesc n hnlt
      have hkpos : 0 < T^[k] n := iterate_pos hpos hn k
      obtain ⟨l, hl⟩ := ih (T^[k] n) hk hkpos
      refine ⟨l + k, ?_⟩
      rw [Function.iterate_add_apply, hl]

/-- **Redundancy audit:** the exact rigidity/Lyapunov pair already proves the
accelerated conclusion, without Baker, a cycle comparison, or boundedness. -/
theorem acceleratedCollatz_of_rigidity_and_lyapunov
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : AcceleratedCollatzConjecture := by
  have hdesc : StrictDescent acceleratedStep := by
    intro m hm
    obtain ⟨N, hN, hlt⟩ := hD m hm (hR.below_threshold m hm)
    exact ⟨N, by omega, hlt⟩
  intro n hn
  exact reachesOne_of_strictDescent acceleratedStep
    (fun _ hm => acceleratedStep_pos hm) hdesc n (by omega)

/-- Boundedness gives an ordered repetition in a deterministic orbit. -/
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

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Well-founded positive-time descent gives boundedness. -/
theorem boundedOrbit_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1) (hdesc : StrictDescent T) :
    EveryPositiveOrbitBounded T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        rw [hdecomp, Function.iterate_add_apply]
        exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Rigidity supplies the frequency premise; Lyapunov supplies descent. -/
theorem strictDescent_of_rigidity_and_lyapunov
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : StrictDescent acceleratedStep := by
  intro n hn
  obtain ⟨N, hN, hdesc⟩ := hD n hn (hR.below_threshold n hn)
  exact ⟨N, by omega, hdesc⟩

/-- Both open interfaces are visible in conditional global boundedness. -/
theorem globalOrbitBounded_of_rigidity_and_lyapunov
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : GlobalOrbitBounded := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded
    (strictDescent_of_rigidity_and_lyapunov hR hD)

/-- Boundedness and positive-cycle exclusion force arrival at `1`. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  rcases hcycles (T^[i] n) ⟨hi, p, hp, hper⟩ with hone | htwo'
  · exact ⟨i, hone⟩
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', htwo']
    exact htwo

/-- Conditional closure of bounded positive orbits and cycle exclusion. -/
theorem acceleratedCollatz_of_bounded_and_cycles
    (hb : GlobalOrbitBounded) (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    AcceleratedCollatzConjecture := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) (by omega)
    (hb n (by omega)) hcycles acceleratedStep_two

/-- [H] All remaining frontier inputs, without any carry field. The finite
exclusion inside `baker` must be supplied by the proved `k ≤ 19` certificate
when this interface is assembled. -/
structure DiophantineAndDescentFrontier (c kappa : ℝ) : Prop where
  baker : EffectiveBakerLogLinearBound 19 c kappa
  sharpComparison : SharpCorrectionComparison c kappa NontrivialLargeCycleData
  finitePrefixRigidity : DiophantineFinitePrefixRigidity
  lyapunovDescent : LyapunovDescentHypothesis

/-- **Conditional Level 8 closure.** Baker and the sharp comparison exclude
nontrivial cycles; finite-prefix rigidity and Lyapunov descent rule out
unbounded positive orbits. No unconditional Collatz claim is made.
`acceleratedCollatz_of_rigidity_and_lyapunov` shows that the last two inputs
alone already suffice; the Baker/comparison inputs are therefore redundant
for this combined implication, though not for standalone cycle exclusion. -/
theorem collatz_of_diophantine_and_descent_frontier {c kappa : ℝ}
    (hB : EffectiveBakerLogLinearBound 19 c kappa)
    (hcompare : SharpCorrectionComparison c kappa NontrivialLargeCycleData)
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : AcceleratedCollatzConjecture :=
  acceleratedCollatz_of_bounded_and_cycles
    (globalOrbitBounded_of_rigidity_and_lyapunov hR hD)
    (onlyTrivialPositiveCycles_of_baker_and_sharpComparison hB hcompare)

/-- Residual form with the numerical Baker tail separated from the two proved
finite cycle inputs. This is the minimal interface after the `k ≤ 19` and
`S = 1` certificates have been supplied. -/
theorem collatz_of_diophantine_and_descent_frontier_residual {c kappa : ℝ}
    (hTail : EffectiveBakerLogLinearTail c kappa 19)
    (hcompare : SharpCorrectionComparison c kappa ResidualLargeCycleData)
    (hfinite : FinitePositiveCycleExclusion 19)
    (honeOdd : OneOddPositiveCycleExclusion)
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : AcceleratedCollatzConjecture := by
  have hB : EffectiveBakerLogLinearBound 19 c kappa :=
    effectiveBakerLogLinearBound_of_tail (by norm_num) hTail hfinite
  exact acceleratedCollatz_of_bounded_and_cycles
    (globalOrbitBounded_of_rigidity_and_lyapunov hR hD)
    (onlyTrivialPositiveCycles_of_baker_residualComparison_and_oneOdd
      hB hcompare honeOdd)

/-- Packaged form of the same conditional closure. -/
theorem collatz_of_frontier_package {c kappa : ℝ}
    (h : DiophantineAndDescentFrontier c kappa) : AcceleratedCollatzConjecture :=
  collatz_of_diophantine_and_descent_frontier
    h.baker h.sharpComparison h.finitePrefixRigidity h.lyapunovDescent


/-- Final residual frontier with the finite `k ≤ 19` and `S = 1` inputs
already discharged by the proved arithmetic component. -/
theorem collatz_of_diophantine_and_descent_frontier_proved_finite {c kappa : ℝ}
    (hTail : EffectiveBakerLogLinearTail c kappa 19)
    (hcompare : SharpCorrectionComparison c kappa ResidualLargeCycleData)
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : AcceleratedCollatzConjecture :=
  collatz_of_diophantine_and_descent_frontier_residual hTail hcompare
    finitePositiveCycleExclusion_19 oneOddPositiveCycleExclusion hR hD

end CollatzMasterArchitecture

/-!
# Exact legacy diophantine/Lyapunov frontier adapter

The direct strict-descent hypothesis is deliberately not used here.  The
legacy Lyapunov hypothesis retains its frequency premise and is applied after
`DiophantineFinitePrefixRigidity`.  The two fields group cycles and divergence;
rigidity remains a separate visible open proposition inside the latter.
-/

namespace CollatzMasterFrontier

open CollatzMasterArchitecture


/-- Cycle side after the proved finite-period and one-odd exclusions. -/
def DiophantineCycleFrontier (c kappa : ℝ) : Prop :=
  EffectiveBakerLogLinearTail c kappa 19 ∧
    SharpCorrectionComparison c kappa ResidualLargeCycleData

/-- Divergence side, retaining both exact legacy open propositions. -/
def LyapunovFrontier : Prop :=
  DiophantineFinitePrefixRigidity ∧ LyapunovDescentHypothesis

/-- Two open problem groups, without hiding rigidity inside strict descent. -/
structure DiophantineDescentFrontier (c kappa : ℝ) : Prop where
  cycles : DiophantineCycleFrontier c kappa
  divergence : LyapunovFrontier

/-- The V2 and master accelerated steps are equal by their formulas. -/
theorem arch_acceleratedStep_eq :
    acceleratedStep = CollatzMaster.acceleratedStep := by
  funext n
  rfl

/-- The corresponding orbit equality. -/
theorem arch_acceleratedOrbit_eq (n k : ℕ) :
    acceleratedOrbit n k = CollatzMaster.acceleratedOrbit n k := by
  unfold acceleratedOrbit CollatzMaster.acceleratedOrbit
  rw [arch_acceleratedStep_eq]

/-- **Conditional final closure with the exact legacy hypotheses.** The finite
`k ≤ 19` and `S = 1` inputs are discharged in V2. -/
theorem collatz_of_diophantine_and_descent_frontier {c kappa : ℝ}
    (H : DiophantineDescentFrontier c kappa) :
    CollatzMaster.AcceleratedCollatzConjecture ∧
      CollatzMaster.StandardCollatzConjecture := by
  have hacc : CollatzMaster.AcceleratedCollatzConjecture := by
    intro n hn
    obtain ⟨k, hk⟩ := collatz_of_diophantine_and_descent_frontier_proved_finite
      H.cycles.1 H.cycles.2 H.divergence.1 H.divergence.2 n (by omega)
    refine ⟨k, ?_⟩
    rw [← arch_acceleratedOrbit_eq]
    exact hk
  exact ⟨hacc, CollatzMaster.acceleratedCollatz_iff_standardCollatz.mp hacc⟩

/-- The exact legacy rigidity and Lyapunov pair already implies the accelerated
conclusion.  Baker and sharp comparison are therefore redundant for this
combined theorem, though they independently exclude cycles. -/
theorem accelerated_of_legacy_rigidity_and_lyapunov
    (H : LyapunovFrontier) : CollatzMaster.AcceleratedCollatzConjecture := by
  intro n hn
  obtain ⟨k, hk⟩ := acceleratedCollatz_of_rigidity_and_lyapunov
    H.1 H.2 n (by omega)
  refine ⟨k, ?_⟩
  rw [← arch_acceleratedOrbit_eq]
  exact hk

end CollatzMasterFrontier

/-!
# Kernel-checked hierarchy record

Every field is inhabited by a declaration already proved in this module.  The
`Type` record can therefore include an actual coherent 2-adic witness as well
as proof fields.  It does not contain an inhabitant of the open diophantine or
Lyapunov frontier: only the universally quantified conditional closure.
-/

namespace CollatzMaster

open Filter Topology


/-- Exact Terras density statement from Level 1. -/
abbrev TerrasDensityClaim : Prop :=
  Tendsto (fun N : ℕ =>
    (((Finset.Ico 2 (2 ^ N)).filter (fun n =>
      ∀ k ≤ N, n ≤ CollatzDeltaErgodic.acceleratedOrbit n k)).card : ℝ) /
    ((Finset.Ico 2 (2 ^ N)).card : ℝ)) atTop (𝓝 0)

/-- Exact expanded density-one statement from Level 2. -/
abbrev KorecDensityClaim (θ : ℝ) : Prop :=
  Tendsto (fun k : ℕ => ((CollatzSublinearEntropy.goodBlock θ k).card : ℝ) /
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ)) atTop (𝓝 1)

/-- Exact integer Böhm–Sontacchi identity from the Level 3 arithmetic core. -/
abbrev BoehmSontacchiClaim : Prop :=
  ∀ n k : ℕ, (2 : ℤ) ^ k *
      (CollatzDiophantineRigidity.acceleratedOrbit n k : ℤ) =
    (3 : ℤ) ^ CollatzDiophantineRigidity.cycleOdds n k * (n : ℤ) +
      CollatzDiophantineRigidity.cycleCorrectionZ n k

/-- Exact constructive finitary pigeonhole from Level 5. -/
abbrev ConstructivePigeonholeClaim : Prop :=
  ∀ {n : ℕ}, CollatzLevel5Bounded.OrbitBounded n →
    ∃ L i p : ℕ, 0 < p ∧ i + p ≤ 2 ^ L ∧
      CollatzLevel5Bounded.acceleratedOrbit
        (CollatzLevel5Bounded.acceleratedOrbit n i) p =
        CollatzLevel5Bounded.acceleratedOrbit n i

/-- Installed Legendre approximation criterion used in Level 6. -/
abbrev LegendreClaim : Prop :=
  ∀ {ξ : ℝ} {q : ℚ}, |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) →
    ∃ j : ℕ, (GenContFract.of ξ).convs j = (q : ℝ)

/-- Exact ordinary-kernel certificate for periods through nineteen. -/
abbrev SmallPeriod19Claim : Prop :=
  ∀ n : Fin 573, ∀ k : Fin 20, 3 ≤ n.val → 1 ≤ k.val →
    CollatzLevel7FiniteKernel.acceleratedOrbit n.val k.val ≠ n.val

/-- Conjunction of the master equivalences proved in this module. -/
abbrev MasterEquivalencesClaim : Prop :=
  (AcceleratedCollatzConjecture ↔ CarryOverflowNonPersistence) ∧
    (AcceleratedCollatzConjecture ↔
      GlobalOrbitBounded ∧ OnlyTrivialPositiveCycles acceleratedStep) ∧
    (AcceleratedCollatzConjecture ↔
      BoxPointwise (fun n => ∃ m, acceleratedOrbit n m = 1))

/-- Final hierarchy record.  Every field is discharged below. -/
structure DeltaZFC_Collatz_Hierarchy : Type where
  terras_density : TerrasDensityClaim
  korec_density_one : ∀ θ : ℝ, CollatzSublinearEntropy.thetaKorec < θ → θ < 1 →
    KorecDensityClaim θ
  boehm_sontacchi : BoehmSontacchiClaim
  coherent_2adic_witness : Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.Coherent2AdicInt
  constructive_pigeonhole : ConstructivePigeonholeClaim
  legendre_criterion : LegendreClaim
  small_period_19 : SmallPeriod19Claim
  standard_equivalence : AcceleratedCollatzConjecture ↔ StandardCollatzConjecture
  master_equivalences : MasterEquivalencesClaim
  /-- The open frontier is an input of this universally quantified closure,
  not an inhabited field of the hierarchy record. -/
  conditional_frontier_closure : ∀ {c kappa : ℝ},
    CollatzMasterFrontier.DiophantineDescentFrontier c kappa →
      AcceleratedCollatzConjecture ∧ StandardCollatzConjecture

/-- The complete, kernel-instantiated hierarchy certificate. -/
def deltaZFC_collatz_hierarchy : DeltaZFC_Collatz_Hierarchy where
  terras_density := CollatzDeltaErgodic.terras_density
  korec_density_one := CollatzSublinearEntropy.korec_dyadic_density_one
  boehm_sontacchi :=
    CollatzDiophantineRigidity.two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ
  coherent_2adic_witness := Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natTo2Adic 1
  constructive_pigeonhole := CollatzLevel5Bounded.exists_positive_period_of_orbitBounded
  legendre_criterion := CollatzContinuedFractions.legendre_of_exact_hypothesis
  small_period_19 := CollatzLevel7FiniteKernel.smallPeriod19_fin_certificate
  standard_equivalence := acceleratedCollatz_iff_standardCollatz
  master_equivalences := collatz_master_equivalences
  conditional_frontier_closure :=
    CollatzMasterFrontier.collatz_of_diophantine_and_descent_frontier

end CollatzMaster
