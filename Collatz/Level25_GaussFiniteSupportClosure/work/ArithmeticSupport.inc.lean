/-
Integration fragment: insert after the autonomous Level24 base, whose sealed
namespace and affine API are CollatzGaussClosure.  No import is repeated
here.  Every declaration is uniform; the five audit certificates use only
small kernel decide.
-/

namespace CollatzGaussClosure

/-- Membership in a binary power shell determines `Nat.size`.  This direction
needs no lower bound on `L`; at `L = 0` its hypotheses are contradictory. -/
theorem level25_size_eq_of_shell {n L : ℕ}
    (hlo : 2 ^ (L - 1) ≤ n) (hhi : n < 2 ^ L) :
    Nat.size n = L := by
  have hlower : L - 1 < Nat.size n := Nat.lt_size.mpr hlo
  have hupper : Nat.size n ≤ L := Nat.size_le.mpr hhi
  omega

/-- For positive `L`, binary size is exactly membership in its power shell. -/
theorem level25_size_eq_iff_shell {n L : ℕ} (hL : 1 ≤ L) :
    Nat.size n = L ↔ 2 ^ (L - 1) ≤ n ∧ n < 2 ^ L := by
  constructor
  · intro hsize
    subst L
    constructor
    · apply Nat.lt_size.mp
      omega
    · exact Nat.lt_size_self n
  · rintro ⟨hlo, hhi⟩
    exact level25_size_eq_of_shell hlo hhi

/-- Negated form of the exact size/shell characterization. -/
theorem level25_size_ne_iff_not_shell {n L : ℕ} (hL : 1 ≤ L) :
    Nat.size n ≠ L ↔ ¬(2 ^ (L - 1) ≤ n ∧ n < 2 ^ L) :=
  not_congr (level25_size_eq_iff_shell hL)

/-- A positive natural divisible by `d` is at least `d`. -/
theorem level25_le_of_dvd {d x : ℕ} (hx : 0 < x) (hd : d ∣ x) : d ≤ x :=
  Nat.le_of_dvd hx hd

/-- No positive natural strictly below `d` is divisible by `d`. -/
theorem level25_not_dvd_of_pos_of_lt {d x : ℕ}
    (hx : 0 < x) (hlt : x < d) : ¬d ∣ x := by
  intro hd
  have hle : d ≤ x := Nat.le_of_dvd hx hd
  omega

/-- Divisibility of `x + 1` by a power of two supplies the matching lower
bound, without any separate positivity proof at the use site. -/
theorem level25_two_pow_le_of_dvd_add_one {x m : ℕ}
    (hd : 2 ^ m ∣ x + 1) : 2 ^ m ≤ x + 1 :=
  Nat.le_of_dvd (by omega) hd

/-- If only a non-strict upper bound is available, positive divisibility
forces equality at the divisor rather than a contradiction. -/
theorem level25_eq_of_dvd_of_le {d x : ℕ}
    (hx : 0 < x) (hle : x ≤ d) (hd : d ∣ x) : x = d :=
  Nat.le_antisymm hle (Nat.le_of_dvd hx hd)

/-- The strict upper-bound/divisibility contradiction needed for all-true
suffixes, packaged without natural subtraction. -/
theorem level25_not_two_pow_dvd_add_one_of_lt {x m : ℕ}
    (hlt : x + 1 < 2 ^ m) : ¬2 ^ m ∣ x + 1 := by
  intro hd
  have hle : 2 ^ m ≤ x + 1 := level25_two_pow_le_of_dvd_add_one hd
  omega

/-- Integer analogue of the positive-dividend divisor bound. -/
theorem level25_int_not_dvd_of_pos_of_lt {d x : ℤ}
    (hx : 0 < x) (hlt : x < d) : ¬d ∣ x := by
  intro hd
  have hle : d ≤ x := Int.le_of_dvd hx hd
  exact (not_lt_of_ge hle) hlt

/-- Cast a natural affine equality to the integers without introducing
subtraction or changing any term. -/
theorem level25_int_affine_of_nat {p q x n c : ℕ}
    (h : p * x = q * n + c) :
    (p : ℤ) * (x : ℤ) = (q : ℤ) * (n : ℤ) + (c : ℤ) := by
  exact_mod_cast h

/-- Exact integer form of the sealed Level24 accelerated affine identity. -/
theorem level25_affine_identity_int (n k : ℕ) :
    (2 : ℤ) ^ k * (acceleratedOrbit n k : ℤ) =
      (3 : ℤ) ^ cycleOdds n k * (n : ℤ) + (cycleCorrection n k : ℤ) := by
  have h := congrArg (fun x : ℕ => (x : ℤ)) (affine_identity n k)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using h

/-- The correction cap casts to integer subtraction; no side condition on
`S ≤ k` is needed because the elapsed-time exponent remains `k - S` on both
sides.  The natural subtraction `3 ^ S - 2 ^ S` is licensed by `2 ≤ 3`. -/
theorem level25_correctionCap_cast (S k : ℕ) :
    (((3 ^ S - 2 ^ S) * 2 ^ (k - S) : ℕ) : ℤ) =
      ((3 : ℤ) ^ S - 2 ^ S) * 2 ^ (k - S) := by
  have h23 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide) S
  simp only [Nat.cast_mul, Nat.cast_sub h23, Nat.cast_pow, Nat.cast_ofNat]

/-- Cast the natural affine gap to an integer gap under its exact order
hypothesis. -/
theorem level25_affineGap_cast {S k : ℕ} (hgap : 3 ^ S ≤ 2 ^ k) :
    ((2 ^ k - 3 ^ S : ℕ) : ℤ) = (2 : ℤ) ^ k - (3 : ℤ) ^ S := by
  simp only [Nat.cast_sub hgap, Nat.cast_pow, Nat.cast_ofNat]

/-- Reassemble a power of two after splitting its exponent, avoiding any
truncated additive correction. -/
theorem level25_two_pow_sub_mul {S k : ℕ} (hSk : S ≤ k) :
    2 ^ (k - S) * 2 ^ S = 2 ^ k := by
  rw [← pow_add, Nat.sub_add_cancel hSk]

/-- Boundary certificate: the full size/shell equivalence cannot drop
`1 ≤ L`; its left side is true and its right side false at `n = L = 0`. -/
theorem level25_audit_shell_equivalence_needs_positive_L :
    Nat.size 0 = 0 ∧ ¬(2 ^ (0 - 1) ≤ 0 ∧ 0 < 2 ^ (0 : ℕ)) := by decide

/-- Boundary certificate: the upper shell inequality alone does not determine
size; here `0 < 2 ^ 2` but `Nat.size 0 ≠ 2`. -/
theorem level25_audit_shell_needs_lower_bound :
    0 < 2 ^ (2 : ℕ) ∧ Nat.size 0 ≠ 2 := by decide

/-- Boundary certificate: the lower shell inequality alone does not determine
size; here `2 ^ (2 - 1) ≤ 4` but `Nat.size 4 ≠ 2`. -/
theorem level25_audit_shell_needs_upper_bound :
    2 ^ (2 - 1) ≤ (4 : ℕ) ∧ Nat.size 4 ≠ 2 := by decide

/-- Boundary certificate: positivity of the dividend is essential to the
divisor lower bound, since every natural divides zero. -/
theorem level25_audit_divisor_bound_needs_positive_dividend :
    (2 : ℕ) ∣ 0 ∧ ¬2 ≤ 0 := by decide

/-- Boundary certificate: strictness of `x + 1 < 2 ^ m` cannot be relaxed to
`≤`; equality at `x = 7`, `m = 3` is compatible with divisibility. -/
theorem level25_audit_power_bound_must_be_strict :
    7 + 1 ≤ 2 ^ (3 : ℕ) ∧ 2 ^ (3 : ℕ) ∣ 7 + 1 := by decide

end CollatzGaussClosure
