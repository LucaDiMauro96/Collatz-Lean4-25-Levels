import Mathlib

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

set_option warningAsError true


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
