import Mathlib

set_option warningAsError true
set_option autoImplicit false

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

namespace CollatzLevel6BitBalance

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

#print axioms CollatzLevel6BitBalance.size_acceleratedStep_add_one_of_even_pos
#print axioms CollatzLevel6BitBalance.size_acceleratedStep_of_odd_overflow
#print axioms CollatzLevel6BitBalance.size_acceleratedStep_of_odd_nonoverflow
#print axioms CollatzLevel6BitBalance.size_orbit_balance
#print axioms CollatzLevel6BitBalance.size_orbit_add_k_le
#print axioms CollatzLevel6BitBalance.size_orbit_add_k_eq_iff_allOddOverflow
#print axioms CollatzLevel6BitBalance.size_orbit_add_k_eq_of_allOddOverflow
#print axioms CollatzLevel6BitBalance.size_orbit_add_k_eq_of_noOddOverflow
#print axioms CollatzLevel6BitBalance.test_zero_counterexample
#print axioms CollatzLevel6BitBalance.test_one_allOddOverflow
#print axioms CollatzLevel6BitBalance.test_nine_noOddOverflow
#print axioms CollatzLevel6BitBalance.test_nine_two_steps

end CollatzLevel6BitBalance
