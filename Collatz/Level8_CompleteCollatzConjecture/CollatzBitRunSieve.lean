import Mathlib

/-!
# Accelerated Collatz bit runs and a finite bit-length sieve

This autonomous module proves elementary odd-prefix and modulo-four formulas,
ordinary-kernel certificates below `4096`, and a conditional equivalence between
windowed bit-length descent and carry/overflow non-persistence.

Two literal bounds in the original brief are false and are not asserted here.
At `n = 27` there is no size descent at a positive time at most `60`; the sharp
uniform finite-range bound is `88`.  Also, residue one modulo four gives value
descent but not necessarily strict size descent: `5 ↦ 8 ↦ 4`, while sizes of
both `5` and `4` are `3`.  The modulo-four and minimality statements below use
the corrected forms.  Nothing here is an unconditional global Collatz claim.
-/

set_option warningAsError true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace CollatzBitRunSieve

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n : ℕ) (r : ℕ) : ℕ := acceleratedStep^[r] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (r : ℕ) :
    acceleratedOrbit n (r + 1) = acceleratedStep (acceleratedOrbit n r) := by
  exact Function.iterate_succ_apply' acceleratedStep r n

theorem acceleratedOrbit_succ' (n : ℕ) (r : ℕ) :
    acceleratedOrbit n (r + 1) = acceleratedOrbit (acceleratedStep n) r := by
  exact Function.iterate_succ_apply acceleratedStep r n

@[simp] theorem acceleratedOrbit_one (n : ℕ) :
    acceleratedOrbit n 1 = acceleratedStep n := by
  rw [show 1 = 0 + 1 by omega, acceleratedOrbit_succ, acceleratedOrbit_zero]

theorem acceleratedOrbit_two (n : ℕ) :
    acceleratedOrbit n 2 = acceleratedStep (acceleratedStep n) := by
  rw [show 2 = 1 + 1 by omega, acceleratedOrbit_succ, acceleratedOrbit_one]

theorem acceleratedStep_of_even {n : ℕ} (hn : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, hn]

theorem acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  simp [acceleratedStep, hnot]

theorem acceleratedStep_of_even_mod {n : ℕ} (hn : n % 2 = 0) :
    acceleratedStep n = n / 2 := by
  exact acceleratedStep_of_even (Nat.even_iff.mpr hn)

theorem acceleratedStep_of_odd_mod {n : ℕ} (hn : n % 2 = 1) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  exact acceleratedStep_of_odd (Nat.odd_iff.mpr hn)

/-- The bit-size cutoff is exactly `4096`, including at zero. -/
theorem size_le_twelve_iff_lt_4096 {n : ℕ} : Nat.size n ≤ 12 ↔ n < 4096 := by
  rw [Nat.size_le]

/-- The exact odd-step identity, without natural-number division in its
conclusion. -/
theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  rw [acceleratedStep_of_odd hn]
  have heven : Even (3 * n + 1) := by
    obtain ⟨k, rfl⟩ := hn
    exact ⟨3 * k + 2, by ring⟩
  exact Nat.two_mul_div_two_of_even heven

/-- Subtraction-free data attached to an odd prefix.  The positivity of `m`
is automatic, including for the empty prefix at `n = 0`. -/
theorem oddPrefix_data (n : ℕ) (r : ℕ)
    (hodd : ∀ j < r, Odd (acceleratedOrbit n j)) :
    ∃ m : ℕ, n + 1 = 2 ^ r * m ∧
      acceleratedOrbit n r + 1 = 3 ^ r * m ∧ 0 < m := by
  induction r with
  | zero =>
      exact ⟨n + 1, by simp, by simp, by omega⟩
  | succ r ih =>
      have hprefix : ∀ j < r, Odd (acceleratedOrbit n j) := by
        intro j hj
        exact hodd j (Nat.lt_trans hj (Nat.lt_succ_self r))
      obtain ⟨m, hn, horbit, hmpos⟩ := ih hprefix
      have hxodd : Odd (acceleratedOrbit n r) := hodd r (Nat.lt_succ_self r)
      have hevenSucc : Even (acceleratedOrbit n r + 1) := by
        obtain ⟨a, ha⟩ := hxodd
        refine ⟨a + 1, ?_⟩
        omega
      have hprodOdd : Odd (3 ^ r) := (by decide : Odd 3).pow
      have hmeven : Even m := by
        by_contra hmeven
        have hmodd : Odd m := Nat.not_even_iff_odd.mp hmeven
        have hoddProd : Odd (3 ^ r * m) := hprodOdd.mul hmodd
        rw [← horbit] at hoddProd
        exact (Nat.not_even_iff_odd.mpr hoddProd) hevenSucc
      obtain ⟨q, hq⟩ := hmeven
      have hn' : n + 1 = 2 ^ (r + 1) * q := by
        calc
          n + 1 = 2 ^ r * m := hn
          _ = 2 ^ r * (q + q) := by rw [hq]
          _ = 2 ^ (r + 1) * q := by ring
      have horbit' : acceleratedOrbit n (r + 1) + 1 = 3 ^ (r + 1) * q := by
        have hstep := two_mul_acceleratedStep_of_odd hxodd
        have horbitEq : acceleratedOrbit n r + 1 = 2 * (3 ^ r * q) := by
          calc
            acceleratedOrbit n r + 1 = 3 ^ r * m := horbit
            _ = 3 ^ r * (q + q) := by rw [hq]
            _ = 2 * (3 ^ r * q) := by ring
        rw [acceleratedOrbit_succ]
        have hpow : 3 ^ (r + 1) * q = 3 * (3 ^ r * q) := by ring
        rw [hpow]
        omega
      have hqpos : 0 < q := by
        by_contra hqpos
        have hqzero : q = 0 := Nat.eq_zero_of_not_pos hqpos
        rw [hqzero] at hn'
        simp at hn'
      exact ⟨q, hn', horbit', hqpos⟩

/-- The requested closed formula for an initial run of odd iterates. -/
theorem oddPrefix_closedForm (n : ℕ) (r : ℕ)
    (hodd : ∀ j < r, Odd (acceleratedOrbit n j)) :
    ∃ m : ℕ, n + 1 = 2 ^ r * m ∧
      acceleratedOrbit n r = 3 ^ r * m - 1 ∧ 0 < m := by
  obtain ⟨m, hn, horbit, hm⟩ := oddPrefix_data n r hodd
  exact ⟨m, hn, Nat.eq_sub_of_add_eq horbit, hm⟩

/-- With a positive input, the requested form includes `1 ≤ m`. -/
theorem oddPrefix_closedForm_pos {n : ℕ} (_hn : 1 ≤ n) (r : ℕ)
    (hodd : ∀ j < r, Odd (acceleratedOrbit n j)) :
    ∃ m : ℕ, 1 ≤ m ∧ n + 1 = 2 ^ r * m ∧
      acceleratedOrbit n r = 3 ^ r * m - 1 := by
  obtain ⟨m, hrep, hformula, hm⟩ := oddPrefix_closedForm n r hodd
  exact ⟨m, hm, hrep, hformula⟩

/-- An odd prefix of length `r` forces `2 ^ r ≤ n + 1`. -/
theorem two_pow_le_add_one_of_oddPrefix (n : ℕ) (r : ℕ)
    (hodd : ∀ j < r, Odd (acceleratedOrbit n j)) :
    2 ^ r ≤ n + 1 := by
  obtain ⟨m, hn, _, hm⟩ := oddPrefix_data n r hodd
  calc
    2 ^ r = 2 ^ r * 1 := by rw [mul_one]
    _ ≤ 2 ^ r * m := Nat.mul_le_mul_left _ hm
    _ = n + 1 := hn.symm

/-- `Nat.size n` is an upper bound for the length of every odd prefix. -/
theorem oddPrefix_le_size (n : ℕ) (r : ℕ)
    (hodd : ∀ j < r, Odd (acceleratedOrbit n j)) :
    r ≤ Nat.size n := by
  have hlow : 2 ^ r ≤ n + 1 := two_pow_le_add_one_of_oddPrefix n r hodd
  have hhigh : n + 1 ≤ 2 ^ Nat.size n := Nat.lt_size_self n
  have hpow : 2 ^ r ≤ 2 ^ Nat.size n := hlow.trans hhigh
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

/-- If the odd prefix extends through position `r`, its length `r + 1` also
satisfies the bit-length bound. -/
theorem add_one_le_size_of_oddPrefix_through {n : ℕ} (r : ℕ)
    (hodd : ∀ j < r + 1, Odd (acceleratedOrbit n j)) :
    r + 1 ≤ Nat.size n := oddPrefix_le_size n (r + 1) hodd

/-- A maximal odd prefix is followed by an even iterate.  The hypothesis
`Nat.size n ≤ r` says that no longer odd prefix is possible; the usual maximal
prefix is the special case `r = Nat.size n`. -/
theorem even_of_oddPrefix_of_size_le {n : ℕ} (r : ℕ)
    (hodd : ∀ j < r, Odd (acceleratedOrbit n j))
    (hr : Nat.size n ≤ r) : Even (acceleratedOrbit n r) := by
  apply Nat.not_odd_iff_even.mp
  intro hxodd
  have hextended : ∀ j < r + 1, Odd (acceleratedOrbit n j) := by
    intro j hj
    have hjle : j ≤ r := Nat.le_of_lt_succ hj
    rcases Nat.eq_or_lt_of_le hjle with hjr | hjr
    · simpa [hjr] using hxodd
    · exact hodd j hjr
  have hbound := add_one_le_size_of_oddPrefix_through r hextended
  omega

/-- The common maximal-prefix formulation. -/
theorem even_after_oddPrefix_of_eq_size {n : ℕ} {r : ℕ}
    (hodd : ∀ j < r, Odd (acceleratedOrbit n j))
    (hr : r = Nat.size n) : Even (acceleratedOrbit n r) := by
  exact even_of_oddPrefix_of_size_le r hodd (by omega)


/-- The slightly sharper size formulation obtained directly from
`2 ^ r ≤ n + 1`. -/
theorem oddPrefix_lt_size_add_one (n : ℕ) (r : ℕ)
    (hodd : ∀ j < r, Odd (acceleratedOrbit n j)) :
    r < Nat.size (n + 1) :=
  Nat.lt_size.mpr (two_pow_le_add_one_of_oddPrefix n r hodd)

/-- Literal maximality: an odd prefix that cannot be extended by one position
is followed by an even iterate. -/
theorem even_of_maximalOddPrefix {n : ℕ} {r : ℕ}
    (hodd : ∀ j < r, Odd (acceleratedOrbit n j))
    (hmax : ¬ ∀ j < r + 1, Odd (acceleratedOrbit n j)) :
    Even (acceleratedOrbit n r) := by
  apply Nat.not_odd_iff_even.mp
  intro hxodd
  apply hmax
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjr | hjr
  · simpa [hjr] using hxodd
  · exact hodd j hjr

/-- An even iterate occurs at one of the positions `0, ..., Nat.size n`. -/
theorem exists_even_orbit_le_size (n : ℕ) :
    ∃ r ≤ Nat.size n, Even (acceleratedOrbit n r) := by
  classical
  by_cases h : ∀ j < Nat.size n + 1, Odd (acceleratedOrbit n j)
  · have hbound := oddPrefix_le_size n (Nat.size n + 1) h
    omega
  · push Not at h
    obtain ⟨r, hr, hnot⟩ := h
    exact ⟨r, by omega, Nat.not_odd_iff_even.mp hnot⟩

/-- Converse direction: the displayed divisibility representation really does
produce an odd prefix of the corresponding length. -/
theorem oddPrefix_of_add_one_eq (n : ℕ) (r : ℕ) (m : ℕ)
    (hn : n + 1 = 2 ^ r * m) :
    ∀ j < r, Odd (acceleratedOrbit n j) := by
  induction r generalizing n m with
  | zero =>
      intro j hj
      omega
  | succ r ih =>
      have heven : Even (n + 1) := by
        refine ⟨2 ^ r * m, ?_⟩
        calc
          n + 1 = 2 ^ (r + 1) * m := hn
          _ = (2 ^ r * m) + (2 ^ r * m) := by ring
      have hnodd : Odd n := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have hstep : acceleratedStep n + 1 = 2 ^ r * (3 * m) := by
        have htwo := two_mul_acceleratedStep_of_odd hnodd
        have hpow : 2 ^ (r + 1) * m = 2 * (2 ^ r * m) := by ring
        rw [hpow] at hn
        have htarget : 2 ^ r * (3 * m) = 3 * (2 ^ r * m) := by ring
        rw [htarget]
        omega
      intro j hj
      cases j with
      | zero => simpa using hnodd
      | succ j =>
          have hrec := ih (acceleratedStep n) (3 * m) hstep j (by omega)
          have hshift : acceleratedOrbit n (j + 1) =
              acceleratedOrbit (acceleratedStep n) j := by
            exact Function.iterate_succ_apply acceleratedStep j n
          rw [hshift]
          exact hrec

/-- Mersenne inputs realize the divisibility representation with multiplier
one. -/
theorem mersenne_oddPrefix (r : ℕ) :
    ∀ j < r, Odd (acceleratedOrbit (2 ^ r - 1) j) := by
  apply oddPrefix_of_add_one_eq (2 ^ r - 1) r 1
  have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  simpa using Nat.sub_add_cancel hp

/-- The bit length of `2 ^ r - 1` is exactly `r`. -/
theorem size_two_pow_sub_one (r : ℕ) : Nat.size (2 ^ r - 1) = r := by
  cases r with
  | zero => decide
  | succ r =>
      apply Nat.le_antisymm
      · apply Nat.size_le.mpr
        have hp : 0 < 2 ^ (r + 1) := Nat.two_pow_pos _
        omega
      · have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        have hp : 0 < 2 ^ r := Nat.two_pow_pos _
        have hlt : r < Nat.size (2 ^ (r + 1) - 1) := by
          apply Nat.lt_size.mpr
          omega
        omega

/-- The `Nat.size` odd-prefix bound is sharp for every possible length, and
the following iterate is even. -/
theorem mersenne_attains_size_bound (r : ℕ) :
    (∀ j < r, Odd (acceleratedOrbit (2 ^ r - 1) j)) ∧
      Nat.size (2 ^ r - 1) = r ∧
      Even (acceleratedOrbit (2 ^ r - 1) r) := by
  have hodd := mersenne_oddPrefix r
  have hsize := size_two_pow_sub_one r
  exact ⟨hodd, hsize, even_after_oddPrefix_of_eq_size hodd hsize.symm⟩

/-- Positive halving decreases bit length by exactly one. -/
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
  rw [acceleratedStep_of_even_mod heven, hsize]

/-! ## Exact residue-class formulas -/

/-- Two accelerated steps divide a multiple of four by four. -/
theorem acceleratedOrbit_two_of_mod_four_eq_zero {n : ℕ} (hn : n % 4 = 0) :
    acceleratedOrbit n 2 = n / 4 := by
  have hn2 : n % 2 = 0 := by omega
  have hhalf : (n / 2) % 2 = 0 := by omega
  rw [acceleratedOrbit_two, acceleratedStep_of_even_mod hn2,
    acceleratedStep_of_even_mod hhalf]
  omega

/-- On numbers congruent to `2 (mod 4)`, one accelerated step is halving. -/
theorem acceleratedStep_of_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) :
    acceleratedStep n = n / 2 := by
  exact acceleratedStep_of_even_mod (by omega)

/-- Two steps on `n = 1 (mod 4)` implement `(3*n+1)/4`. -/
theorem acceleratedOrbit_two_of_mod_four_eq_one {n : ℕ} (hn : n % 4 = 1) :
    acceleratedOrbit n 2 = (3 * n + 1) / 4 := by
  have hn2 : n % 2 = 1 := by omega
  have hfirst : ((3 * n + 1) / 2) % 2 = 0 := by omega
  rw [acceleratedOrbit_two, acceleratedStep_of_odd_mod hn2,
    acceleratedStep_of_even_mod hfirst]
  omega

/-- The residue-one formula gives strict numerical descent for `5 ≤ n`. -/
theorem acceleratedOrbit_two_lt_of_mod_four_eq_one {n : ℕ}
    (hn : n % 4 = 1) (hn5 : 5 ≤ n) : acceleratedOrbit n 2 < n := by
  rw [acceleratedOrbit_two_of_mod_four_eq_one hn]
  omega

/-- In residue class one the bit length cannot increase after two steps, but
it can remain equal. -/
theorem size_acceleratedOrbit_two_le_of_mod_four_eq_one {n : ℕ}
    (hn : n % 4 = 1) (hn5 : 5 ≤ n) :
    Nat.size (acceleratedOrbit n 2) ≤ Nat.size n := by
  exact Nat.size_le_size (Nat.le_of_lt
    (acceleratedOrbit_two_lt_of_mod_four_eq_one hn hn5))

/-- Multiples of four lose exactly two bits in two accelerated steps. -/
theorem size_acceleratedOrbit_two_add_two_of_mod_four_eq_zero {n : ℕ}
    (hn : n % 4 = 0) (hn4 : 4 ≤ n) :
    Nat.size (acceleratedOrbit n 2) + 2 = Nat.size n := by
  have hn2 : n % 2 = 0 := by omega
  have hhalf : (n / 2) % 2 = 0 := by omega
  have hstep : acceleratedStep n = n / 2 := acceleratedStep_of_even_mod hn2
  have hhalfpos : 0 < n / 2 := Nat.div_pos (by omega) (by norm_num)
  have hsteppos : 0 < acceleratedStep n := by rwa [hstep]
  have hfirst := size_acceleratedStep_add_one_of_even_pos (by omega) hn2
  have hsecond := size_acceleratedStep_add_one_of_even_pos hsteppos
    (n := acceleratedStep n) (by rwa [hstep])
  rw [← acceleratedOrbit_two] at hsecond
  omega

/-- Numbers congruent to `2 (mod 4)` lose exactly one bit in one step. -/
theorem size_acceleratedStep_add_one_of_mod_four_eq_two {n : ℕ}
    (hn : n % 4 = 2) (hn6 : 6 ≤ n) :
    Nat.size (acceleratedStep n) + 1 = Nat.size n := by
  exact size_acceleratedStep_add_one_of_even_pos (by omega) (by omega)

/-- The requested strict two-step size inequality in residue class one is
false already at the first permitted input. -/
theorem residue_one_size_descent_counterexample_five :
    5 ≤ 5 ∧ 5 % 4 = 1 ∧ acceleratedOrbit 5 2 = 4 ∧
      Nat.size (acceleratedOrbit 5 2) = Nat.size 5 := by
  decide

/-- A second boundary check: the numerical descent is strict although the
bit length is unchanged. -/
theorem residue_one_size_descent_counterexample_thirteen :
    5 ≤ 13 ∧ 13 % 4 = 1 ∧ acceleratedOrbit 13 2 = 10 ∧
      10 < 13 ∧ Nat.size (acceleratedOrbit 13 2) = Nat.size 13 := by
  decide

/-! ## Corrected two-step sieve -/

/-- Away from residue class three, two steps suffice for either a strict bit
length descent or a strict numerical descent.  The second alternative is
necessary: it cannot generally be strengthened to bit length descent in the
residue-one case. -/
theorem exists_two_step_size_or_value_descent_of_mod_four_ne_three {n : ℕ}
    (hn : 3 ≤ n) (hmod : n % 4 ≠ 3) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧
      (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
        acceleratedOrbit n k < n) := by
  have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
  rcases hc with h0 | h1 | h2
  · refine ⟨2, by omega, by omega, Or.inl ?_⟩
    have hs := size_acceleratedOrbit_two_add_two_of_mod_four_eq_zero h0 (by omega)
    omega
  · exact ⟨2, by omega, by omega, Or.inr
      (acceleratedOrbit_two_lt_of_mod_four_eq_one h1 (by omega))⟩
  · refine ⟨1, by omega, by omega, Or.inl ?_⟩
    rw [acceleratedOrbit_one]
    have hs := size_acceleratedStep_add_one_of_mod_four_eq_two h2 (by omega)
    omega

/-- Consequently, absence of both kinds of descent at times one and two forces
the residue class three.  No minimality assumption is needed. -/
theorem mod_four_eq_three_of_no_two_step_size_or_value_descent {n : ℕ}
    (hn : 3 ≤ n)
    (hno : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧
      (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
        acceleratedOrbit n k < n)) : n % 4 = 3 := by
  by_contra hmod
  exact hno (exists_two_step_size_or_value_descent_of_mod_four_ne_three hn hmod)

/-- The size-only two-step statement has the weaker correct conclusion `1` or
`3` modulo four.  Residue one cannot be removed, as the examples `5` and `13`
show. -/
theorem mod_four_eq_one_or_three_of_no_two_step_size_descent {n : ℕ}
    (hn : 3 ≤ n)
    (hno : ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧
      Nat.size (acceleratedOrbit n k) < Nat.size n) :
    n % 4 = 1 ∨ n % 4 = 3 := by
  by_cases h3 : n % 4 = 3
  · exact Or.inr h3
  · obtain ⟨k, hk1, hk2, hsize | hvalue⟩ :=
      exists_two_step_size_or_value_descent_of_mod_four_ne_three hn h3
    · exact False.elim (hno ⟨k, hk1, hk2, hsize⟩)
    · have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
      rcases hc with h0 | h1 | h2
      · have hs := size_acceleratedOrbit_two_add_two_of_mod_four_eq_zero h0
          (by omega)
        exact False.elim (hno ⟨2, by omega, by omega, by omega⟩)
      · exact Or.inl h1
      · have hs := size_acceleratedStep_add_one_of_mod_four_eq_two h2 (by omega)
        exact False.elim (hno ⟨1, by omega, by omega, by
          rw [acceleratedOrbit_one]
          omega⟩)

/-! ## Minimal counterexample to eventual strict size descent -/

/-- If `n` is a minimal numerical counterexample to eventual strict size
descent, its residue modulo four must be three.  In the residue-one case we
apply minimality to the strictly smaller value after two steps; equality of
its size with `Nat.size n` is harmless. -/
theorem mod_four_eq_three_of_minimal_eventual_size_descent_counterexample
    {n : ℕ} (hn : 3 ≤ n)
    (hminimal : ∀ m : ℕ, 3 ≤ m → m < n →
      ∃ k : ℕ, 1 ≤ k ∧ Nat.size (acceleratedOrbit m k) < Nat.size m)
    (hcounter : ¬ ∃ k : ℕ, 1 ≤ k ∧
      Nat.size (acceleratedOrbit n k) < Nat.size n) : n % 4 = 3 := by
  by_contra h3
  have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
  rcases hc with h0 | h1 | h2
  · have hs := size_acceleratedOrbit_two_add_two_of_mod_four_eq_zero h0 (by omega)
    exact hcounter ⟨2, by omega, by omega⟩
  · have hformula := acceleratedOrbit_two_of_mod_four_eq_one h1
    have hvalue : acceleratedOrbit n 2 < n :=
      acceleratedOrbit_two_lt_of_mod_four_eq_one h1 (by omega)
    have hthree : 3 ≤ acceleratedOrbit n 2 := by
      rw [hformula]
      omega
    obtain ⟨k, hk, hdesc⟩ := hminimal (acceleratedOrbit n 2) hthree hvalue
    refine hcounter ⟨k + 2, by omega, ?_⟩
    have horbit : acceleratedOrbit n (k + 2) =
        acceleratedOrbit (acceleratedOrbit n 2) k := by
      simp only [acceleratedOrbit, Function.iterate_add_apply]
    rw [horbit]
    exact lt_of_lt_of_le hdesc (Nat.size_le_size (Nat.le_of_lt hvalue))
  · have hs := size_acceleratedStep_add_one_of_mod_four_eq_two h2 (by omega)
    refine hcounter ⟨1, by omega, ?_⟩
    rw [acceleratedOrbit_one]
    omega

/-- Fuel-bounded search which carries the orbit value forward instead of
recomputing it for each candidate time.  The indices checked are exactly
`start, ..., start + fuel - 1`. -/
def findSizeDescentAux (n : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | _, _, 0 => none
  | x, k, fuel + 1 =>
      if Nat.size x < Nat.size n then some k
      else findSizeDescentAux n (acceleratedStep x) (k + 1) fuel

/-- Search the positive times `1, ..., 88`. -/
def findSizeDescent (n : ℕ) : Option ℕ :=
  findSizeDescentAux n (acceleratedStep n) 1 88

/-- A result of the search is a genuine orbit time with strict size descent. -/
theorem findSizeDescentAux_spec {n x start fuel k : ℕ}
    (hstart : 1 ≤ start) (hx : x = acceleratedOrbit n start)
    (h : findSizeDescentAux n x start fuel = some k) :
    start ≤ k ∧ k < start + fuel ∧
      Nat.size (acceleratedOrbit n k) < Nat.size n := by
  induction fuel generalizing x start with
  | zero => simp [findSizeDescentAux] at h
  | succ fuel ih =>
      rw [findSizeDescentAux] at h
      by_cases hdesc : Nat.size x < Nat.size n
      · simp only [hdesc, if_pos, Option.some.injEq] at h
        subst k
        exact ⟨le_rfl, by omega, by simpa only [hx] using hdesc⟩
      · simp only [hdesc] at h
        have hnext : acceleratedStep x = acceleratedOrbit n (start + 1) := by
          calc
            acceleratedStep x = acceleratedStep (acceleratedOrbit n start) := by rw [hx]
            _ = acceleratedOrbit n (start + 1) := (acceleratedOrbit_succ n start).symm
        rcases ih (x := acceleratedStep x) (start := start + 1)
          (by omega) hnext h with ⟨hsk, hkf, hkd⟩
        exact ⟨by omega, by omega, hkd⟩

/-- Fuel-bounded search for arrival at one. -/
def findOneAux : ℕ → ℕ → ℕ → Option ℕ
  | _, _, 0 => none
  | x, k, fuel + 1 =>
      if x = 1 then some k else findOneAux (acceleratedStep x) (k + 1) fuel

/-- Search the times `0, ..., 150`. -/
def findOne (n : ℕ) : Option ℕ := findOneAux n 0 151

/-- A result of the arrival search is a genuine orbit time arriving at one. -/
theorem findOneAux_spec {n x start fuel k : ℕ}
    (hx : x = acceleratedOrbit n start)
    (h : findOneAux x start fuel = some k) :
    start ≤ k ∧ k < start + fuel ∧ acceleratedOrbit n k = 1 := by
  induction fuel generalizing x start with
  | zero => simp [findOneAux] at h
  | succ fuel ih =>
      rw [findOneAux] at h
      by_cases hone : x = 1
      · simp only [hone, if_pos, Option.some.injEq] at h
        subst k
        exact ⟨le_rfl, by omega, by simpa only [hx] using hone⟩
      · simp only [hone] at h
        have hnext : acceleratedStep x = acceleratedOrbit n (start + 1) := by
          calc
            acceleratedStep x = acceleratedStep (acceleratedOrbit n start) := by rw [hx]
            _ = acceleratedOrbit n (start + 1) := (acceleratedOrbit_succ n start).symm
        rcases ih (x := acceleratedStep x) (start := start + 1) hnext h with
          ⟨hsk, hkf, hk1⟩
        exact ⟨by omega, by omega, hk1⟩


/-- Ordinary-kernel check for inputs 3 through 130. -/
theorem size_descent_search_certificate_00 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 3)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 131 through 258. -/
theorem size_descent_search_certificate_01 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 131)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 259 through 386. -/
theorem size_descent_search_certificate_02 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 259)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 387 through 514. -/
theorem size_descent_search_certificate_03 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 387)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 515 through 642. -/
theorem size_descent_search_certificate_04 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 515)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 643 through 770. -/
theorem size_descent_search_certificate_05 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 643)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 771 through 898. -/
theorem size_descent_search_certificate_06 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 771)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 899 through 1026. -/
theorem size_descent_search_certificate_07 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 899)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1027 through 1154. -/
theorem size_descent_search_certificate_08 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 1027)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1155 through 1282. -/
theorem size_descent_search_certificate_09 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 1155)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1283 through 1410. -/
theorem size_descent_search_certificate_10 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 1283)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1411 through 1538. -/
theorem size_descent_search_certificate_11 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 1411)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1539 through 1666. -/
theorem size_descent_search_certificate_12 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 1539)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1667 through 1794. -/
theorem size_descent_search_certificate_13 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 1667)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1795 through 1922. -/
theorem size_descent_search_certificate_14 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 1795)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1923 through 2050. -/
theorem size_descent_search_certificate_15 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 1923)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2051 through 2178. -/
theorem size_descent_search_certificate_16 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 2051)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2179 through 2306. -/
theorem size_descent_search_certificate_17 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 2179)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2307 through 2434. -/
theorem size_descent_search_certificate_18 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 2307)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2435 through 2562. -/
theorem size_descent_search_certificate_19 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 2435)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2563 through 2690. -/
theorem size_descent_search_certificate_20 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 2563)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2691 through 2818. -/
theorem size_descent_search_certificate_21 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 2691)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2819 through 2946. -/
theorem size_descent_search_certificate_22 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 2819)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2947 through 3074. -/
theorem size_descent_search_certificate_23 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 2947)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3075 through 3202. -/
theorem size_descent_search_certificate_24 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 3075)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3203 through 3330. -/
theorem size_descent_search_certificate_25 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 3203)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3331 through 3458. -/
theorem size_descent_search_certificate_26 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 3331)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3459 through 3586. -/
theorem size_descent_search_certificate_27 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 3459)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3587 through 3714. -/
theorem size_descent_search_certificate_28 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 3587)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3715 through 3842. -/
theorem size_descent_search_certificate_29 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 3715)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3843 through 3970. -/
theorem size_descent_search_certificate_30 :
    ∀ i : Fin 128, (findSizeDescent (i.val + 3843)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3971 through 4095. -/
theorem size_descent_search_certificate_31 :
    ∀ i : Fin 125, (findSizeDescent (i.val + 3971)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1 through 128. -/
theorem reaches_one_search_certificate_00 :
    ∀ i : Fin 128, (findOne (i.val + 1)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 129 through 256. -/
theorem reaches_one_search_certificate_01 :
    ∀ i : Fin 128, (findOne (i.val + 129)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 257 through 384. -/
theorem reaches_one_search_certificate_02 :
    ∀ i : Fin 128, (findOne (i.val + 257)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 385 through 512. -/
theorem reaches_one_search_certificate_03 :
    ∀ i : Fin 128, (findOne (i.val + 385)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 513 through 640. -/
theorem reaches_one_search_certificate_04 :
    ∀ i : Fin 128, (findOne (i.val + 513)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 641 through 768. -/
theorem reaches_one_search_certificate_05 :
    ∀ i : Fin 128, (findOne (i.val + 641)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 769 through 896. -/
theorem reaches_one_search_certificate_06 :
    ∀ i : Fin 128, (findOne (i.val + 769)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 897 through 1024. -/
theorem reaches_one_search_certificate_07 :
    ∀ i : Fin 128, (findOne (i.val + 897)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1025 through 1152. -/
theorem reaches_one_search_certificate_08 :
    ∀ i : Fin 128, (findOne (i.val + 1025)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1153 through 1280. -/
theorem reaches_one_search_certificate_09 :
    ∀ i : Fin 128, (findOne (i.val + 1153)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1281 through 1408. -/
theorem reaches_one_search_certificate_10 :
    ∀ i : Fin 128, (findOne (i.val + 1281)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1409 through 1536. -/
theorem reaches_one_search_certificate_11 :
    ∀ i : Fin 128, (findOne (i.val + 1409)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1537 through 1664. -/
theorem reaches_one_search_certificate_12 :
    ∀ i : Fin 128, (findOne (i.val + 1537)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1665 through 1792. -/
theorem reaches_one_search_certificate_13 :
    ∀ i : Fin 128, (findOne (i.val + 1665)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1793 through 1920. -/
theorem reaches_one_search_certificate_14 :
    ∀ i : Fin 128, (findOne (i.val + 1793)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 1921 through 2048. -/
theorem reaches_one_search_certificate_15 :
    ∀ i : Fin 128, (findOne (i.val + 1921)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2049 through 2176. -/
theorem reaches_one_search_certificate_16 :
    ∀ i : Fin 128, (findOne (i.val + 2049)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2177 through 2304. -/
theorem reaches_one_search_certificate_17 :
    ∀ i : Fin 128, (findOne (i.val + 2177)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2305 through 2432. -/
theorem reaches_one_search_certificate_18 :
    ∀ i : Fin 128, (findOne (i.val + 2305)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2433 through 2560. -/
theorem reaches_one_search_certificate_19 :
    ∀ i : Fin 128, (findOne (i.val + 2433)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2561 through 2688. -/
theorem reaches_one_search_certificate_20 :
    ∀ i : Fin 128, (findOne (i.val + 2561)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2689 through 2816. -/
theorem reaches_one_search_certificate_21 :
    ∀ i : Fin 128, (findOne (i.val + 2689)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2817 through 2944. -/
theorem reaches_one_search_certificate_22 :
    ∀ i : Fin 128, (findOne (i.val + 2817)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 2945 through 3072. -/
theorem reaches_one_search_certificate_23 :
    ∀ i : Fin 128, (findOne (i.val + 2945)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3073 through 3200. -/
theorem reaches_one_search_certificate_24 :
    ∀ i : Fin 128, (findOne (i.val + 3073)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3201 through 3328. -/
theorem reaches_one_search_certificate_25 :
    ∀ i : Fin 128, (findOne (i.val + 3201)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3329 through 3456. -/
theorem reaches_one_search_certificate_26 :
    ∀ i : Fin 128, (findOne (i.val + 3329)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3457 through 3584. -/
theorem reaches_one_search_certificate_27 :
    ∀ i : Fin 128, (findOne (i.val + 3457)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3585 through 3712. -/
theorem reaches_one_search_certificate_28 :
    ∀ i : Fin 128, (findOne (i.val + 3585)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3713 through 3840. -/
theorem reaches_one_search_certificate_29 :
    ∀ i : Fin 128, (findOne (i.val + 3713)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3841 through 3968. -/
theorem reaches_one_search_certificate_30 :
    ∀ i : Fin 128, (findOne (i.val + 3841)).isSome = true := by
  decide

/-- Ordinary-kernel check for inputs 3969 through 4095. -/
theorem reaches_one_search_certificate_31 :
    ∀ i : Fin 127, (findOne (i.val + 3969)).isSome = true := by
  decide

/-- The complete finite search certificate, combined in 32 small chunks. -/
theorem size_descent_search_certificate (n : Fin 4093) :
    (findSizeDescent (n.val + 3)).isSome = true := by
  have hq : n.val / 128 < 32 := by omega
  interval_cases h : n.val / 128
  · have hval : n.val % 128 + 3 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_00 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 131 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_01 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 259 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_02 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 387 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_03 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 515 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_04 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 643 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_05 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 771 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_06 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 899 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_07 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1027 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_08 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1155 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_09 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1283 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_10 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1411 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_11 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1539 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_12 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1667 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_13 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1795 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_14 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1923 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_15 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2051 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_16 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2179 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_17 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2307 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_18 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2435 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_19 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2563 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_20 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2691 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_21 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2819 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_22 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2947 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_23 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3075 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_24 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3203 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_25 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3331 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_26 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3459 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_27 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3587 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_28 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3715 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_29 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3843 = n.val + 3 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using size_descent_search_certificate_30 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3971 = n.val + 3 := by omega
    have hr : n.val % 128 < 125 := by omega
    simpa only [hval] using size_descent_search_certificate_31 ⟨n.val % 128, hr⟩

/-- The complete finite arrival certificate, combined in 32 small chunks. -/
theorem reaches_one_search_certificate (n : Fin 4095) :
    (findOne (n.val + 1)).isSome = true := by
  have hq : n.val / 128 < 32 := by omega
  interval_cases h : n.val / 128
  · have hval : n.val % 128 + 1 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_00 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 129 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_01 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 257 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_02 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 385 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_03 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 513 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_04 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 641 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_05 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 769 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_06 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 897 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_07 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1025 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_08 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1153 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_09 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1281 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_10 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1409 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_11 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1537 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_12 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1665 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_13 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1793 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_14 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 1921 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_15 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2049 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_16 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2177 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_17 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2305 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_18 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2433 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_19 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2561 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_20 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2689 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_21 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2817 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_22 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 2945 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_23 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3073 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_24 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3201 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_25 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3329 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_26 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3457 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_27 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3585 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_28 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3713 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_29 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3841 = n.val + 1 := by omega
    have hr : n.val % 128 < 128 := by omega
    simpa only [hval] using reaches_one_search_certificate_30 ⟨n.val % 128, hr⟩
  · have hval : n.val % 128 + 3969 = n.val + 1 := by omega
    have hr : n.val % 128 < 127 := by omega
    simpa only [hval] using reaches_one_search_certificate_31 ⟨n.val % 128, hr⟩

/-- Convert the finite search certificate to the requested natural-number
quantifiers, with the false bound 60 corrected to 88. -/
theorem exists_size_descent_of_three_le_of_lt_4096 {n : ℕ}
    (hn3 : 3 ≤ n) (hn : n < 4096) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 88 ∧
      Nat.size (acceleratedOrbit n k) < Nat.size n := by
  have hmem : n - 3 < 4093 := by omega
  have hval : (n - 3) + 3 = n := by omega
  have hcert : (findSizeDescent n).isSome = true := by
    simpa only [hval] using size_descent_search_certificate ⟨n - 3, hmem⟩
  cases hfind : findSizeDescent n with
  | none => simp [hfind] at hcert
  | some k =>
      have hx : acceleratedStep n = acceleratedOrbit n 1 := by
        simp
      have hsearch : findSizeDescentAux n (acceleratedStep n) 1 88 = some k := by
        simpa only [findSizeDescent] using hfind
      rcases findSizeDescentAux_spec (by omega) hx hsearch with
        ⟨hk1, hk89, hdesc⟩
      exact ⟨k, by omega, by omega, hdesc⟩

/-- Every positive input below 4096 reaches one by time 150. -/
theorem exists_reaches_one_bounded_of_one_le_of_lt_4096 {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n < 4096) :
    ∃ k : ℕ, k ≤ 150 ∧ acceleratedOrbit n k = 1 := by
  have hmem : n - 1 < 4095 := by omega
  have hval : (n - 1) + 1 = n := by omega
  have hcert : (findOne n).isSome = true := by
    simpa only [hval] using reaches_one_search_certificate ⟨n - 1, hmem⟩
  cases hfind : findOne n with
  | none => simp [hfind] at hcert
  | some k =>
      have hsearch : findOneAux n 0 151 = some k := by
        simpa only [findOne] using hfind
      rcases findOneAux_spec (n := n) (x := n) (start := 0) rfl hsearch with
        ⟨_, hk151, hk1⟩
      exact ⟨k, by omega, hk1⟩

/-- Requested arrival form, with an unbounded natural-number existential. -/
theorem exists_reaches_one_of_one_le_of_lt_4096 {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n < 4096) :
    ∃ k : ℕ, acceleratedOrbit n k = 1 := by
  rcases exists_reaches_one_bounded_of_one_le_of_lt_4096 hn1 hn with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

/-- No positive time through 60 gives strict bit-length descent from 27. -/
theorem no_size_descent_27_through_60 :
    ¬ ∃ k : Fin 61, 1 ≤ k.val ∧
      Nat.size (acceleratedOrbit 27 k.val) < Nat.size 27 := by
  decide

/-- The first strict bit-length descent from 27 occurs at time 65. -/
theorem size_descent_27_at_65 :
    Nat.size (acceleratedOrbit 27 65) < Nat.size 27 := by
  decide

/-- The universal 60-bound requested in the brief is therefore false. -/
theorem requested_size_descent_60_is_false :
    ¬ (∀ n : ℕ, 3 ≤ n → n < 4096 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 60 ∧
        Nat.size (acceleratedOrbit n k) < Nat.size n) := by
  intro h
  rcases h 27 (by omega) (by omega) with ⟨k, hk1, hk60, hdesc⟩
  exact no_size_descent_27_through_60 ⟨⟨k, by omega⟩, hk1, hdesc⟩

/-- Time 88 is necessary for the uniform certificate: 2223 has no earlier
strict bit-length descent. -/
theorem no_size_descent_2223_through_87 :
    ¬ ∃ k : Fin 88, 1 ≤ k.val ∧
      Nat.size (acceleratedOrbit 2223 k.val) < Nat.size 2223 := by
  decide

/-- Time 150 is necessary for the uniform arrival certificate. -/
theorem no_arrival_3711_through_149 :
    ¬ ∃ k : Fin 150, acceleratedOrbit 3711 k.val = 1 := by
  decide

theorem acceleratedOrbit_add (n m k : ℕ) :
    acceleratedOrbit n (m + k) = acceleratedOrbit (acceleratedOrbit n m) k := by
  simpa [acceleratedOrbit, Nat.add_comm] using
    (Function.iterate_add_apply acceleratedStep k m n)

/-- A positive input has a positive accelerated step. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : Even n
  · rw [acceleratedStep_of_even h]
    obtain ⟨r, hr⟩ := h
    rw [hr]
    exact Nat.div_pos (by omega) (by norm_num)
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [acceleratedStep_of_odd ho]
    exact Nat.div_pos (by omega) (by norm_num)

/-- Positivity is inherited by every accelerated iterate. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [show k + 1 = k + 1 by rfl, acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- A smaller binary size implies a smaller natural value. -/
theorem lt_of_size_lt {a b : ℕ} (h : Nat.size a < Nat.size b) : a < b := by
  by_contra hab
  have hba : b ≤ a := by omega
  exact (Nat.not_le_of_gt h) (Nat.size_le_size hba)

/-- Canonical carry/overflow non-persistence, including its numerical-descent
alternative. This proposition is not inhabited here. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
      acceleratedOrbit n k < n)

/-- A positive-time bit-length descent whose witness is bounded by a function
of the initial binary size. -/
def WindowedBitLengthDescent (W : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ W (Nat.size n) ∧
    Nat.size (acceleratedOrbit n k) < Nat.size n

/-- Carry non-persistence gives an unwindowed positive-time size descent.
The proof is strong induction on the smaller numerical iterate supplied by
Carry. The small residual cases are `1` and `2`; at starting value `3`, the
latter takes one further step to `1`. -/
theorem sizeDescent_of_carry (hcarry : CarryOverflowNonPersistence) :
    ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
      Nat.size (acceleratedOrbit n k) < Nat.size n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      obtain ⟨k, hk, hsize | hvalue⟩ := hcarry n hn
      · exact ⟨k, hk, hsize⟩
      · have hxpos : 0 < acceleratedOrbit n k :=
          acceleratedOrbit_pos (by omega) k
        by_cases hx : 3 ≤ acceleratedOrbit n k
        · obtain ⟨j, hj, hjdesc⟩ := ih _ hvalue hx
          refine ⟨k + j, by omega, ?_⟩
          rw [acceleratedOrbit_add]
          exact hjdesc.trans_le (Nat.size_le_size (Nat.le_of_lt hvalue))
        · by_cases hx1 : acceleratedOrbit n k = 1
          · refine ⟨k, hk, ?_⟩
            rw [hx1, Nat.size_one]
            exact Nat.lt_size.mpr (by norm_num; omega)
          · have hx2 : acceleratedOrbit n k = 2 := by omega
            by_cases hn4 : 4 ≤ n
            · refine ⟨k, hk, ?_⟩
              rw [hx2]
              have htwo : Nat.size 2 = 2 := by decide
              rw [htwo]
              exact Nat.lt_size.mpr (by norm_num; exact hn4)
            · have hn3 : n = 3 := by omega
              subst n
              refine ⟨k + 1, by omega, ?_⟩
              rw [acceleratedOrbit_succ, hx2]
              decide

/-- Pointwise size descents can be given a uniform bound for each binary size:
there are only the finitely many candidates in `Finset.range (2 ^ L)`. -/
theorem exists_windowed_of_carry (hcarry : CarryOverflowNonPersistence) :
    ∃ W : ℕ → ℕ, WindowedBitLengthDescent W := by
  classical
  have hpoint := sizeDescent_of_carry hcarry
  have htotal : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      (3 ≤ n → Nat.size (acceleratedOrbit n k) < Nat.size n) := by
    intro n
    by_cases hn : 3 ≤ n
    · obtain ⟨k, hk, hdesc⟩ := hpoint n hn
      exact ⟨k, hk, fun _ => hdesc⟩
    · exact ⟨1, le_rfl, fun h => (hn h).elim⟩
  choose k hk hdesc using htotal
  refine ⟨fun L => ∑ i ∈ Finset.range (2 ^ L), k i, ?_⟩
  intro n hn
  refine ⟨k n, hk n, ?_, hdesc n hn⟩
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (k i))
    (Finset.mem_range.mpr (Nat.lt_size_self n))

/-- The bounded-window formulation and Carry non-persistence are equivalent.
The reverse implication uses both well-founded descent and finite
uniformization; neither proposition is proved unconditionally. -/
theorem exists_windowed_iff_carry :
    (∃ W : ℕ → ℕ, WindowedBitLengthDescent W) ↔
      CarryOverflowNonPersistence := by
  constructor
  · rintro ⟨W, hW⟩ n hn
    obtain ⟨k, hk, _hkW, hdesc⟩ := hW n hn
    exact ⟨k, hk, Or.inl hdesc⟩
  · exact exists_windowed_of_carry

/-- Transport a certificate on `n < 2 ^ L` to the equivalent hypothesis
`Nat.size n ≤ L`. This theorem is intentionally bounded. -/
theorem bounded_window_of_finite_certificate {L B : ℕ}
    (hcert : ∀ n : ℕ, 3 ≤ n → n < 2 ^ L → ∃ k : ℕ,
      1 ≤ k ∧ k ≤ B ∧ Nat.size (acceleratedOrbit n k) < Nat.size n) :
    ∀ n : ℕ, 3 ≤ n → Nat.size n ≤ L → ∃ k : ℕ,
      1 ≤ k ∧ k ≤ B ∧ Nat.size (acceleratedOrbit n k) < Nat.size n := by
  intro n hn hsize
  exact hcert n hn (Nat.size_le.mp hsize)

/-- The requested bound `60` is false at `27`: no time in that range produces
strict `Nat.size` descent. -/
theorem no_size_descent_27_le_60 :
    ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 60 ∧
      Nat.size (acceleratedOrbit 27 k) < Nat.size 27 := by
  have hcert : ∀ k : Fin 61,
      Nat.size 27 ≤ Nat.size (acceleratedOrbit 27 k) := by
    decide
  rintro ⟨k, hkpos, hk60, hdesc⟩
  have hle := hcert ⟨k, by omega⟩
  exact (Nat.not_le_of_gt hdesc) hle

/-- A size descent at `27` occurs at time `65`. -/
theorem descent_27_at_65 :
    Nat.size (acceleratedOrbit 27 65) = 4 ∧ Nat.size 27 = 5 := by
  decide

/-- The sharp finite maximum `88` is necessary at `2223`: no positive time
through `87` gives strict size descent. -/
theorem no_size_descent_2223_le_87 :
    ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 87 ∧
      Nat.size (acceleratedOrbit 2223 k) < Nat.size 2223 := by
  have hcert : ∀ k : Fin 88,
      Nat.size 2223 ≤ Nat.size (acceleratedOrbit 2223 k) := by
    decide
  rintro ⟨k, hkpos, hk87, hdesc⟩
  have hle := hcert ⟨k, by omega⟩
  exact (Nat.not_le_of_gt hdesc) hle

theorem descent_2223_at_88 :
    Nat.size (acceleratedOrbit 2223 88) = 11 ∧ Nat.size 2223 = 12 := by
  decide

/-- Constant window `87` also fails on the bounded size-12 range. -/
theorem not_windowed_87_on_size_le_twelve :
    ¬ (∀ n : ℕ, 3 ≤ n → Nat.size n ≤ 12 → ∃ k : ℕ,
      1 ≤ k ∧ k ≤ 87 ∧ Nat.size (acceleratedOrbit n k) < Nat.size n) := by
  intro h
  obtain ⟨k, hk, hk87, hdesc⟩ := h 2223 (by norm_num) (by decide)
  exact no_size_descent_2223_le_87 ⟨k, hk, hk87, hdesc⟩

/-- Even the bounded size-12 formulation with constant window `60` is false. -/
theorem not_windowed_60_on_size_le_twelve :
    ¬ (∀ n : ℕ, 3 ≤ n → Nat.size n ≤ 12 → ∃ k : ℕ,
      1 ≤ k ∧ k ≤ 60 ∧ Nat.size (acceleratedOrbit n k) < Nat.size n) := by
  intro h
  obtain ⟨k, hk, hk60, hdesc⟩ := h 27 (by norm_num) (by decide)
  exact no_size_descent_27_le_60 ⟨k, hk, hk60, hdesc⟩


/-- The corrected constant window `88` works throughout the size-12 range.
This is a finite theorem, not an inhabitant of global windowed descent. -/
theorem window_88_on_size_le_twelve :
    ∀ n : ℕ, 3 ≤ n → Nat.size n ≤ 12 → ∃ k : ℕ,
      1 ≤ k ∧ k ≤ (fun _ : ℕ => 88) (Nat.size n) ∧
        Nat.size (acceleratedOrbit n k) < Nat.size n := by
  apply bounded_window_of_finite_certificate (L := 12) (B := 88)
  intro n hn hnlt
  exact exists_size_descent_of_three_le_of_lt_4096 hn (by simpa using hnlt)

/-- The same finite window stated using the numerical cutoff. -/
theorem window_88_below_4096 :
    ∀ n : ℕ, 3 ≤ n → n < 4096 → ∃ k : ℕ,
      1 ≤ k ∧ k ≤ (fun _ : ℕ => 88) (Nat.size n) ∧
        Nat.size (acceleratedOrbit n k) < Nat.size n := by
  intro n hn hnlt
  exact window_88_on_size_le_twelve n hn (size_le_twelve_iff_lt_4096.mpr hnlt)

/-- Ordinary kernel computation of the value which refutes the proposed
60-step window at `n = 27`. -/
theorem orbit_27_60 : acceleratedOrbit 27 60 = 35 := by decide

end CollatzBitRunSieve
