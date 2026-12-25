
/-!
# Non-descent consequences of an affine orbit identity

The arithmetic lemmas in this file are deliberately abstract over the function
being iterated and over the affine coefficients. Instantiating `p` and `q` by
`2 ^ k` and `3 ^ S` gives the accelerated-Collatz statements without depending
on a particular implementation of the correction term.

No strict non-descent inequality is asserted. The rational strict inequality
is proved equivalent to strict growth of the endpoint, and equality is proved
equivalent to periodicity of the endpoint.
-/


namespace CollatzNonDescentRigidity

/-- Multiply an endpoint lower bound by the positive affine scale. -/
theorem affine_mul_le_of_le {p q n x c : ℕ}
    (haff : p * x = q * n + c) (hnx : n ≤ x) :
    p * n ≤ q * n + c := by
  calc
    p * n ≤ p * x := Nat.mul_le_mul_left p hnx
    _ = q * n + c := haff

/-- Natural-subtraction form of the affine lower bound.

No hypothesis `q ≤ p` is needed: if `p < q`, the left side is zero. -/
theorem affine_tsub_mul_le {p q n c : ℕ}
    (h : p * n ≤ q * n + c) :
    (p - q) * n ≤ c := by
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  simpa [Nat.add_comm] using h

/-- Endpoint non-descent gives the truncated-subtraction lower bound. -/
theorem affine_tsub_mul_le_of_le {p q n x c : ℕ}
    (haff : p * x = q * n + c) (hnx : n ≤ x) :
    (p - q) * n ≤ c :=
  affine_tsub_mul_le (affine_mul_le_of_le haff hnx)

/-- Integer form of the subtraction inequality, with no truncated subtraction. -/
theorem affine_sub_mul_le_int {p q n c : ℕ}
    (h : p * n ≤ q * n + c) :
    ((p : ℤ) - (q : ℤ)) * (n : ℤ) ≤ (c : ℤ) := by
  have hZ : (p : ℤ) * (n : ℤ) ≤ (q : ℤ) * (n : ℤ) + (c : ℤ) := by
    exact_mod_cast h
  calc
    ((p : ℤ) - (q : ℤ)) * (n : ℤ) =
        (p : ℤ) * (n : ℤ) - (q : ℤ) * (n : ℤ) := by ring
    _ ≤ (c : ℤ) := by linarith

/-- The strict affine inequality is exactly strict endpoint growth. -/
theorem affine_mul_lt_iff {p q n x c : ℕ} (hp : 0 < p)
    (haff : p * x = q * n + c) :
    p * n < q * n + c ↔ n < x := by
  rw [← haff]
  exact Nat.mul_lt_mul_left hp

/-- Equality in the affine lower bound is exactly a fixed endpoint. -/
theorem affine_mul_eq_iff {p q n x c : ℕ} (hp : 0 < p)
    (haff : p * x = q * n + c) :
    p * n = q * n + c ↔ x = n := by
  constructor
  · intro h
    have hmul : p * n = p * x := h.trans haff.symm
    exact (Nat.eq_of_mul_eq_mul_left hp hmul).symm
  · intro h
    subst x
    exact haff

/-- A stronger endpoint form of the non-descent criterion. -/
theorem affine_endpoint_lt_of_two_mul_le_of_correction_lt {p q n x c : ℕ}
    (haff : p * x = q * n + c) (hpq : 2 * q ≤ p) (hc : c < q * n) :
    x < n := by
  by_contra hnot
  have hnx : n ≤ x := Nat.le_of_not_gt hnot
  have hle : p * n ≤ q * n + c := affine_mul_le_of_le haff hnx
  have hdouble : q * n + c < 2 * q * n := by
    calc
      q * n + c < q * n + q * n := Nat.add_lt_add_left hc _
      _ = 2 * q * n := by ring
  have hscale : 2 * q * n ≤ p * n := Nat.mul_le_mul_right n hpq
  exact Nat.lt_irrefl _ (hle.trans_lt (hdouble.trans_le hscale))

/-- Exact natural-division replacement for the affine non-strict inequality. -/
theorem affine_le_add_div_iff {p q n c : ℕ} (hn : 0 < n) :
    p ≤ q + c / n ↔ p * n ≤ q * n + c := by
  constructor
  · intro h
    have hd : p - q ≤ c / n := by
      apply Nat.sub_le_iff_le_add.mpr
      simpa [Nat.add_comm] using h
    have hsub : (p - q) * n ≤ c := (Nat.le_div_iff_mul_le hn).mp hd
    rw [Nat.sub_mul] at hsub
    have h' := Nat.sub_le_iff_le_add.mp hsub
    simpa [Nat.add_comm] using h'
  · intro h
    have hsub : (p - q) * n ≤ c := affine_tsub_mul_le h
    have hd : p - q ≤ c / n := (Nat.le_div_iff_mul_le hn).mpr hsub
    have h' := Nat.sub_le_iff_le_add.mp hd
    simpa [Nat.add_comm] using h'

/-- Prefix non-descent implies the fundamental affine lower bound. -/
theorem nonDescent_mul_le {f : ℕ → ℕ} {n k S c : ℕ}
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    2 ^ k * n ≤ 3 ^ S * n + c := by
  apply affine_mul_le_of_le haff
  cases k with
  | zero => exact Nat.le_refl n
  | succ k => exact hnd (k + 1) (Nat.succ_pos _) (Nat.le_refl _)

/-- Prefix non-descent implies the natural-subtraction consequence. -/
theorem nonDescent_tsub_mul_le {f : ℕ → ℕ} {n k S c : ℕ}
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 ^ k - 3 ^ S) * n ≤ c :=
  affine_tsub_mul_le (nonDescent_mul_le hnd haff)

/-- The requested positive-gap corollary; the stronger general lemma above
also covers truncated subtraction when the gap is not positive. -/
theorem nonDescent_tsub_mul_le_of_gap {f : ℕ → ℕ} {n k S c : ℕ}
    (_hgap : 3 ^ S < 2 ^ k)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 ^ k - 3 ^ S) * n ≤ c :=
  nonDescent_tsub_mul_le hnd haff

/-- Prefix non-descent implies the integer subtraction consequence. -/
theorem nonDescent_sub_mul_le_int {f : ℕ → ℕ} {n k S c : ℕ}
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    ((2 : ℤ) ^ k - (3 : ℤ) ^ S) * (n : ℤ) ≤ (c : ℤ) := by
  have h := affine_sub_mul_le_int (nonDescent_mul_le hnd haff)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Prefix non-descent gives the exact natural-division inequality. -/
theorem nonDescent_le_add_div {f : ℕ → ℕ} {n k S c : ℕ} (hn : 0 < n)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    2 ^ k ≤ 3 ^ S + c / n :=
  (affine_le_add_div_iff hn).mpr (nonDescent_mul_le hnd haff)

/-- The descent criterion, with an explicit witness `j = k`. -/
theorem exists_iterate_lt_of_two_mul_le_of_correction_lt {f : ℕ → ℕ} {n k S c : ℕ}
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c)
    (hpow : 2 * 3 ^ S ≤ 2 ^ k) (hc : c < 3 ^ S * n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ f^[j] n < n := by
  have hk : 0 < k := by
    by_contra hnot
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hnot
    subst k
    have hq : 0 < 3 ^ S := by positivity
    simp only [pow_zero] at hpow
    omega
  have hdrop : f^[k] n < n :=
    affine_endpoint_lt_of_two_mul_le_of_correction_lt haff hpow hc
  exact ⟨k, hk, Nat.le_refl k, hdrop⟩

/-- A fixed `k`-th iterate makes the orbit `k`-periodic. -/
theorem iterate_add_of_fixed {f : ℕ → ℕ} {n k : ℕ}
    (hfixed : f^[k] n = n) (j : ℕ) :
    f^[j + k] n = f^[j] n := by
  rw [Function.iterate_add_apply, hfixed]

/-- A fixed `k`-th iterate is a periodic point in the standard Mathlib sense. -/
theorem isPeriodicPt_of_fixed {f : ℕ → ℕ} {n k : ℕ}
    (hfixed : f^[k] n = n) :
    Function.IsPeriodicPt f k n :=
  hfixed

/-- Rational normal form of the correction ratio. -/
theorem ratio_normal_form {q n c : ℚ} (hq : q ≠ 0) (hn : n ≠ 0) :
    q * (1 + c / (q * n)) = (q * n + c) / n := by
  field_simp [hq, hn]

/-- Exact rational non-strict correction-ratio inequality. -/
theorem ratio_le_iff {p q n c : ℚ} (hn : 0 < n) (hq : 0 < q) :
    p ≤ q * (1 + c / (q * n)) ↔ p * n ≤ q * n + c := by
  rw [ratio_normal_form hq.ne' hn.ne', le_div_iff₀ hn]

/-- Exact rational strict correction-ratio inequality. -/
theorem ratio_lt_iff {p q n c : ℚ} (hn : 0 < n) (hq : 0 < q) :
    p < q * (1 + c / (q * n)) ↔ p * n < q * n + c := by
  rw [ratio_normal_form hq.ne' hn.ne', lt_div_iff₀ hn]

/-- Under an affine identity, rational non-strictness is endpoint non-descent. -/
theorem ratio_le_iff_le_of_affine {p q n x c : ℚ}
    (hp : 0 < p) (hn : 0 < n) (hq : 0 < q)
    (haff : p * x = q * n + c) :
    p ≤ q * (1 + c / (q * n)) ↔ n ≤ x := by
  rw [ratio_le_iff hn hq, ← haff]
  exact mul_le_mul_iff_right₀ hp

/-- Under an affine identity, rational strictness is strict endpoint growth. -/
theorem ratio_lt_iff_lt_of_affine {p q n x c : ℚ}
    (hp : 0 < p) (hn : 0 < n) (hq : 0 < q)
    (haff : p * x = q * n + c) :
    p < q * (1 + c / (q * n)) ↔ n < x := by
  rw [ratio_lt_iff hn hq, ← haff]
  exact mul_lt_mul_iff_right₀ hp

/-- Under an affine identity, equality of the correction ratio is precisely
`x = n`; no non-descent hypothesis is needed for this equivalence. -/
theorem ratio_eq_iff_eq_of_affine {p q n x c : ℚ}
    (hp : 0 < p) (hn : 0 < n) (hq : 0 < q)
    (haff : p * x = q * n + c) :
    p = q * (1 + c / (q * n)) ↔ x = n := by
  rw [ratio_normal_form hq.ne' hn.ne', eq_div_iff hn.ne']
  constructor
  · intro h
    have hmul : p * n = p * x := h.trans haff.symm
    exact (mul_left_cancel₀ hp.ne' hmul).symm
  · intro h
    subst x
    exact haff

/-- Non-descent gives the non-strict rational correction-ratio bound. -/
theorem nonDescent_ratio_le {f : ℕ → ℕ} {n k S c : ℕ} (hn : 0 < n)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 : ℚ) ^ k ≤ (3 : ℚ) ^ S *
      (1 + (c : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) := by
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hq : (0 : ℚ) < (3 : ℚ) ^ S := by positivity
  have hle := nonDescent_mul_le hnd haff
  have hleQ : (2 : ℚ) ^ k * (n : ℚ) ≤
      (3 : ℚ) ^ S * (n : ℚ) + (c : ℚ) := by
    exact_mod_cast hle
  exact (ratio_le_iff hnQ hq).mpr hleQ

/-- The literal strict rational claim is equivalent to strict endpoint growth. -/
theorem nonDescent_ratio_lt_iff {f : ℕ → ℕ} {n k S c : ℕ} (hn : 0 < n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ S *
      (1 + (c : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) ↔ n < f^[k] n := by
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have haffQ : (2 : ℚ) ^ k * (f^[k] n : ℚ) =
      (3 : ℚ) ^ S * (n : ℚ) + (c : ℚ) := by
    exact_mod_cast haff
  have h := ratio_lt_iff_lt_of_affine
    (p := (2 : ℚ) ^ k) (q := (3 : ℚ) ^ S) (n := (n : ℚ))
    (x := (f^[k] n : ℚ)) (c := (c : ℚ))
    (by positivity) hnQ (by positivity) haffQ
  simpa only [Nat.cast_lt] using h

/-- Equality of the rational correction ratio is equivalent to a fixed
endpoint, hence to a cycle of period dividing `k`. -/
theorem nonDescent_ratio_eq_iff {f : ℕ → ℕ} {n k S c : ℕ} (hn : 0 < n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ S *
      (1 + (c : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) ↔ f^[k] n = n := by
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have haffQ : (2 : ℚ) ^ k * (f^[k] n : ℚ) =
      (3 : ℚ) ^ S * (n : ℚ) + (c : ℚ) := by
    exact_mod_cast haff
  simpa only [Nat.cast_inj] using
    (ratio_eq_iff_eq_of_affine
      (p := (2 : ℚ) ^ k) (q := (3 : ℚ) ^ S) (n := (n : ℚ))
      (x := (f^[k] n : ℚ)) (c := (c : ℚ))
      (by positivity) hnQ (by positivity) haffQ)

/-- A fixed endpoint forces equality, so the strict ratio claim fails. -/
theorem nonDescent_ratio_eq_of_fixed {f : ℕ → ℕ} {n k S c : ℕ} (hn : 0 < n)
    (hfixed : f^[k] n = n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ S *
      (1 + (c : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) :=
  (nonDescent_ratio_eq_iff hn haff).mpr hfixed


/-- Non-descent throughout the positive-time prefix. -/
def NonDescentPrefix (n k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j

/-- Canonical accelerated-orbit form of the affine non-descent lower bound. -/
theorem nonDescent_two_pow_mul_le {n k : ℕ} (hnd : NonDescentPrefix n k) :
    2 ^ k * n ≤ 3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [NonDescentPrefix, acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  exact nonDescent_mul_le hnd' haff

/-- Requested positive-gap natural-subtraction consequence. -/
theorem nonDescent_gap_mul_le {n k : ℕ}
    (_hgap : 3 ^ (cycleOdds n k) < 2 ^ k) (hnd : NonDescentPrefix n k) :
    (2 ^ k - 3 ^ (cycleOdds n k)) * n ≤ cycleCorrection n k :=
  affine_tsub_mul_le (nonDescent_two_pow_mul_le hnd)

/-- Integer subtraction form of the canonical non-descent lower bound. -/
theorem nonDescent_gap_mul_le_int {n k : ℕ} (hnd : NonDescentPrefix n k) :
    ((2 : ℤ) ^ k - (3 : ℤ) ^ (cycleOdds n k)) * (n : ℤ) ≤
      (cycleCorrection n k : ℤ) := by
  have h := affine_sub_mul_le_int (nonDescent_two_pow_mul_le hnd)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Exact natural floor-division form of the canonical lower bound. -/
theorem nonDescent_le_correction_div {n k : ℕ} (hn : 0 < n)
    (hnd : NonDescentPrefix n k) :
    2 ^ k ≤ 3 ^ (cycleOdds n k) + cycleCorrection n k / n :=
  (affine_le_add_div_iff hn).mpr (nonDescent_two_pow_mul_le hnd)

/-- Canonical sufficient descent criterion, with the endpoint as witness. -/
theorem exists_descent_of_two_mul_le_of_correction_lt {n k : ℕ}
    (hpow : 2 * 3 ^ (cycleOdds n k) ≤ 2 ^ k)
    (hc : cycleCorrection n k < 3 ^ (cycleOdds n k) * n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ acceleratedOrbit n j < n := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  have h := exists_iterate_lt_of_two_mul_le_of_correction_lt
    (f := acceleratedStep) (n := n) (k := k) (S := cycleOdds n k)
    (c := cycleCorrection n k) haff hpow hc
  simpa only [acceleratedOrbit] using h

/-- Canonical non-strict rational correction-ratio bound. -/
theorem nonDescent_correction_ratio_le {n k : ℕ} (hn : 0 < n)
    (hnd : NonDescentPrefix n k) :
    (2 : ℚ) ^ k ≤ (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [NonDescentPrefix, acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  exact nonDescent_ratio_le hn hnd' haff

/-- The strict rational claim is exactly strict endpoint growth. -/
theorem correction_ratio_lt_iff {n k : ℕ} (hn : 0 < n) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) ↔
      n < acceleratedOrbit n k := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  simpa only [acceleratedOrbit] using
    (nonDescent_ratio_lt_iff (f := acceleratedStep) (n := n) (k := k)
      (S := cycleOdds n k) (c := cycleCorrection n k) hn haff)

/-- A valid conditional strict theorem: strict endpoint growth is an explicit
hypothesis, not derived from non-descent alone. -/
theorem correction_ratio_lt_of_orbit_lt {n k : ℕ} (hn : 0 < n)
    (hgrowth : n < acceleratedOrbit n k) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) :=
  (correction_ratio_lt_iff hn).mpr hgrowth

/-- Under non-descent, non-return is precisely enough to upgrade the
non-strict rational comparison to strictness. -/
theorem correction_ratio_lt_of_nonDescent_ne {n k : ℕ} (hn : 0 < n)
    (hnd : NonDescentPrefix n k) (hne : acceleratedOrbit n k ≠ n) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) := by
  apply correction_ratio_lt_of_orbit_lt hn
  have hle : n ≤ acceleratedOrbit n k := by
    cases k with
    | zero => exact (hne (acceleratedOrbit_zero n)).elim
    | succ k => exact hnd (k + 1) (Nat.succ_pos _) (Nat.le_refl _)
  exact lt_of_le_of_ne hle (Ne.symm hne)

/-- Equality of the rational correction ratio is exactly a return to `n`. -/
theorem correction_ratio_eq_iff {n k : ℕ} (hn : 0 < n) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) ↔
      acceleratedOrbit n k = n := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  simpa only [acceleratedOrbit] using
    (nonDescent_ratio_eq_iff (f := acceleratedStep) (n := n) (k := k)
      (S := cycleOdds n k) (c := cycleCorrection n k) hn haff)

/-- A return forces ratio equality and hence refutes strictness at that prefix. -/
theorem correction_ratio_eq_of_cycle {n k : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) :=
  (correction_ratio_eq_iff hn).mpr hcycle

/-- A fixed accelerated-orbit endpoint is a periodic point. -/
theorem isPeriodicPt_acceleratedStep_of_cycle {n k : ℕ}
    (hcycle : acceleratedOrbit n k = n) :
    Function.IsPeriodicPt acceleratedStep k n := by
  apply isPeriodicPt_of_fixed
  simpa only [acceleratedOrbit] using hcycle

/-- Periodicity in shift form for the canonical accelerated orbit. -/
theorem acceleratedOrbit_add_of_cycle {n k : ℕ}
    (hcycle : acceleratedOrbit n k = n) (j : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit n j := by
  have hfixed : acceleratedStep^[k] n = n := by
    simpa only [acceleratedOrbit] using hcycle
  simpa only [acceleratedOrbit] using iterate_add_of_fixed hfixed j

end CollatzNonDescentRigidity
