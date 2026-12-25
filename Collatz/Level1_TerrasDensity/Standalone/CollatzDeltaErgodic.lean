import Mathlib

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
#print axioms CollatzDeltaErgodic.oddBit_eq_true
#print axioms CollatzDeltaErgodic.oddBit_zero
#print axioms CollatzDeltaErgodic.oddBit_one
#print axioms CollatzDeltaErgodic.collatzStep_of_even
#print axioms CollatzDeltaErgodic.collatzStep_of_odd
#print axioms CollatzDeltaErgodic.acceleratedStep_of_even
#print axioms CollatzDeltaErgodic.acceleratedStep_of_odd
#print axioms CollatzDeltaErgodic.collatzStep_eq_acceleratedStep_of_even
#print axioms CollatzDeltaErgodic.collatzStep_eq_two_mul_acceleratedStep_of_odd
#print axioms CollatzDeltaErgodic.collatzStep_collatzStep_of_odd
#print axioms CollatzDeltaErgodic.collatzStep_pos
#print axioms CollatzDeltaErgodic.acceleratedStep_pos
#print axioms CollatzDeltaErgodic.acceleratedStep_le_two_mul
#print axioms CollatzDeltaErgodic.acceleratedOrbit_zero
#print axioms CollatzDeltaErgodic.acceleratedOrbit_succ
#print axioms CollatzDeltaErgodic.acceleratedOrbit_succ'
#print axioms CollatzDeltaErgodic.acceleratedOrbit_add
#print axioms CollatzDeltaErgodic.acceleratedOrbit_pos
#print axioms CollatzDeltaErgodic.shift_parityVector
#print axioms CollatzDeltaErgodic.oddCount_zero
#print axioms CollatzDeltaErgodic.oddCount_succ
#print axioms CollatzDeltaErgodic.oddCount_le_length
#print axioms CollatzDeltaErgodic.cesaroMean_zero
#print axioms CollatzDeltaErgodic.cesaroMean_nonneg
#print axioms CollatzDeltaErgodic.cesaroMean_le_one
#print axioms CollatzDeltaErgodic.log_two_pos
#print axioms CollatzDeltaErgodic.log_three_pos
#print axioms CollatzDeltaErgodic.thetaCrit_pos
#print axioms CollatzDeltaErgodic.thetaCrit_lt_one
#print axioms CollatzDeltaErgodic.thetaCrit_mem_Ioo
#print axioms CollatzDeltaErgodic.three_rpow_thetaCrit
#print axioms CollatzDeltaErgodic.half_lt_thetaCrit
#print axioms CollatzDeltaErgodic.collatzStep_one
#print axioms CollatzDeltaErgodic.collatzStep_four
#print axioms CollatzDeltaErgodic.collatzStep_two
#print axioms CollatzDeltaErgodic.acceleratedStep_one
#print axioms CollatzDeltaErgodic.acceleratedStep_two
#print axioms CollatzDeltaErgodic.acceleratedOrbit_one_add_two
#print axioms CollatzDeltaErgodic.acceleratedOrbit_one_le_two
#print axioms CollatzDeltaErgodic.exists_prefix_bound
#print axioms CollatzDeltaErgodic.orbitBounded_of_reachesOne
#print axioms CollatzDeltaErgodic.reachesOne_one
#print axioms CollatzDeltaErgodic.reachesOne_two
#print axioms CollatzDeltaErgodic.reachesOne_four
#print axioms CollatzDeltaErgodic.orbitBounded_one
#print axioms CollatzDeltaErgodic.orbitBounded_two
#print axioms CollatzDeltaErgodic.orbitBounded_four
#print axioms CollatzDeltaErgodic.oddBit_eq_decide
#print axioms CollatzDeltaErgodic.parityPrefix_zero
#print axioms CollatzDeltaErgodic.parityPrefix_apply_zero
#print axioms CollatzDeltaErgodic.parityPrefix_apply_succ
#print axioms CollatzDeltaErgodic.parityPrefix_succ
#print axioms CollatzDeltaErgodic.acceleratedStep_modEq_of_modEq_two_mul
#print axioms CollatzDeltaErgodic.modEq_two_pow_succ_of_acceleratedStep_modEq
#print axioms CollatzDeltaErgodic.parityPrefix_mod
#print axioms CollatzDeltaErgodic.parityPrefix_eq_of_modEq
#print axioms CollatzDeltaErgodic.parityPrefix_fin_injective
#print axioms CollatzDeltaErgodic.parityPrefix_eq_iff_modEq
#print axioms CollatzDeltaErgodic.parityPrefix_fin_bijective
#print axioms CollatzDeltaErgodic.parityPrefixFinEquiv_apply
#print axioms CollatzDeltaErgodic.exists_unique_parityPrefix
#print axioms CollatzDeltaErgodic.zmodPrefix_natCast
#print axioms CollatzDeltaErgodic.zmodPrefix_injective
#print axioms CollatzDeltaErgodic.zmodPrefix_bijective
#print axioms CollatzDeltaErgodic.parityPrefixZModEquiv_apply
#print axioms CollatzDeltaErgodic.zmodPrefix_eq_iff
#print axioms CollatzDeltaErgodic.card_range_parityPrefix_eq
#print axioms CollatzDeltaErgodic.uniform_parityPrefix_probability
#print axioms CollatzDeltaErgodic.acceleratedStep_zero
#print axioms CollatzDeltaErgodic.acceleratedStep_one_le
#print axioms CollatzDeltaErgodic.acceleratedStep_iterate_pos
#print axioms CollatzDeltaErgodic.acceleratedStep_iterate_one_le
#print axioms CollatzDeltaErgodic.acceleratedStep_cast_even
#print axioms CollatzDeltaErgodic.acceleratedStep_cast_odd
#print axioms CollatzDeltaErgodic.acceleratedStep_even
#print axioms CollatzDeltaErgodic.acceleratedStep_odd
#print axioms CollatzDeltaErgodic.acceleratedStep_odd_le_two_mul
#print axioms CollatzDeltaErgodic.acceleratedStep_cast_eq_factor
#print axioms CollatzDeltaErgodic.acceleratedStep_iterate_eq_factorProduct
#print axioms CollatzDeltaErgodic.log_acceleratedStep_even
#print axioms CollatzDeltaErgodic.log_acceleratedStep_sub_log_le
#print axioms CollatzDeltaErgodic.log_acceleratedStep_sub_log_le_two
#print axioms CollatzDeltaErgodic.oddCountLyapunov_cast
#print axioms CollatzDeltaErgodic.oddCorrectionSum_le_correctionSum
#print axioms CollatzDeltaErgodic.correctionSum_le
#print axioms CollatzDeltaErgodic.log_iterate_sub_log_le
#print axioms CollatzDeltaErgodic.log_iterate_sub_log_le_cesaro
#print axioms CollatzDeltaErgodic.log_iterate_sub_log_le_coarse
#print axioms CollatzDeltaErgodic.acceleratedStep_iterate_lt_of_oddCountLyapunov_le_of_negative_coarse_slope
#print axioms CollatzDeltaErgodic.log_iterate_le_two_count
#print axioms CollatzDeltaErgodic.acceleratedStep_iterate_lt_of_two_oddCountLyapunov_lt
#print axioms CollatzDeltaErgodic.acceleratedStep_iterate_le_of_two_oddCountLyapunov_le
#print axioms CollatzDeltaErgodic.exists_acceleratedStep_iterate_lt_of_eventually_oddCountLyapunov_le
#print axioms CollatzDeltaErgodic.tendsto_prefixAverage_of_periodic
#print axioms CollatzDeltaErgodic.classical_orbit_one_periodic
#print axioms CollatzDeltaErgodic.accelerated_orbit_one_periodic
#print axioms CollatzDeltaErgodic.trivial_cycle_cesaro_frequency
#print axioms CollatzDeltaErgodic.accelerated_trivial_cycle_cesaro_frequency
#print axioms CollatzDeltaErgodic.accelerated_frequency_ne_classical
#print axioms CollatzDeltaErgodic.not_accelerated_trivial_cycle_frequency_one_third
#print axioms CollatzDeltaErgodic.one_third_lt_log_two_div_log_three
#print axioms CollatzDeltaErgodic.bounded_natSequence_of_periodic
#print axioms CollatzDeltaErgodic.boundedOrbit_of_descent
#print axioms CollatzDeltaErgodic.accelerated_orbit_one_bounded
#print axioms CollatzDeltaErgodic.collatz_bounded_of_descent
#print axioms CollatzDeltaErgodic.fairCoin_apply_singleton
#print axioms CollatzDeltaErgodic.fairCoin_integral_bitValue
#print axioms CollatzDeltaErgodic.cylinder_eq_pi
#print axioms CollatzDeltaErgodic.measurableSet_cylinder
#print axioms CollatzDeltaErgodic.bernMeasure_cylinder
#print axioms CollatzDeltaErgodic.card_prefix_fiber_eq_one
#print axioms CollatzDeltaErgodic.finitePrefix_fraction_eq_cylinder
#print axioms CollatzDeltaErgodic.rangePrefix_fraction_eq_cylinder_of_card
#print axioms CollatzDeltaErgodic.measurePreserving_shift
#print axioms CollatzDeltaErgodic.measurable_bitValue
#print axioms CollatzDeltaErgodic.measurable_coordinateIndicator
#print axioms CollatzDeltaErgodic.integrable_coordinateIndicator
#print axioms CollatzDeltaErgodic.identDistrib_eval
#print axioms CollatzDeltaErgodic.identDistrib_coordinateIndicator
#print axioms CollatzDeltaErgodic.iIndepFun_coordinates
#print axioms CollatzDeltaErgodic.iIndepFun_coordinateIndicator
#print axioms CollatzDeltaErgodic.integral_coordinateIndicator_zero
#print axioms CollatzDeltaErgodic.ae_tendsto_coordinate_average
#print axioms CollatzDeltaErgodic.shift_preimage_cylinder
#print axioms CollatzDeltaErgodic.bernMeasure_shift_preimage_cylinder
#print axioms CollatzDeltaErgodic.shift_iterate_apply
#print axioms CollatzDeltaErgodic.coordinateIndicator_eq_orbit
#print axioms CollatzDeltaErgodic.birkhoffAverage_eq_coordinate_average
#print axioms CollatzDeltaErgodic.ae_tendsto_birkhoffAverage
#print axioms CollatzDeltaErgodic.log_acceleratedStep_sub_log_le_seven
#print axioms CollatzDeltaErgodic.log_orbit_sub_log_le_seven
#print axioms CollatzDeltaErgodic.eleven_twentieth_log_neg
#print axioms CollatzDeltaErgodic.high_average_of_noEarlyDescent
#print axioms CollatzDeltaErgodic.wordOddSum_parityPrefix
#print axioms CollatzDeltaErgodic.symbolicAverage_eq_wordOddSum
#print axioms CollatzDeltaErgodic.mem_highWords
#print axioms CollatzDeltaErgodic.symbolicHigh_eq_preimage
#print axioms CollatzDeltaErgodic.preimage_wordPrefix_singleton
#print axioms CollatzDeltaErgodic.measureReal_cylinder
#print axioms CollatzDeltaErgodic.measureReal_symbolicHigh
#print axioms CollatzDeltaErgodic.measurable_symbolicAverage
#print axioms CollatzDeltaErgodic.measurableSet_symbolicHigh
#print axioms CollatzDeltaErgodic.tendsto_measureReal_symbolicHigh
#print axioms CollatzDeltaErgodic.card_range_filter_highWords
#print axioms CollatzDeltaErgodic.badResidues_subset_high
#print axioms CollatzDeltaErgodic.card_badResidues_le_highWords
#print axioms CollatzDeltaErgodic.badRatio_le_measureReal_symbolicHigh
#print axioms CollatzDeltaErgodic.tendsto_badRatio
#print axioms CollatzDeltaErgodic.badFraction_le_two_badRatio
#print axioms CollatzDeltaErgodic.tendsto_badFraction
#print axioms CollatzDeltaErgodic.terras_density
#print axioms CollatzDeltaErgodic.oddCountLyapunov_eq_oddCount
#print axioms CollatzDeltaErgodic.acceleratedOrbit_eq_eulerProduct
#print axioms CollatzDeltaErgodic.log_acceleratedOrbit_sub_log_le_cesaro
#print axioms CollatzDeltaErgodic.acceleratedOrbit_lt_of_two_oddCount_lt
#print axioms CollatzDeltaErgodic.parityPrefix_fraction_eq_cylinder
#print axioms CollatzDeltaErgodic.collatz_bounded_of_diophantine_rigidity_and_descent
#print axioms CollatzDeltaErgodic.collatz_reachesOne_of_diophantine_rigidity_and_descent
#print axioms CollatzDeltaErgodic.parityPrefixFinEquiv
#print axioms CollatzDeltaErgodic.parityPrefixZModEquiv
