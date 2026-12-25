

/- Integration fragment: place after the sealed Level24 declarations, in the
same namespace (or rename that namespace uniformly with the autonomous base).
It contains only theorems and ordinary comments. -/

namespace CollatzGaussClosure

/-- Time shifting commutes with taking a parity observable. -/
theorem parityVector_add (n k j : ℕ) :
    parityVector n (k + j) = parityVector (acceleratedOrbit n k) j := by
  simp only [parityVector, acceleratedOrbit_add]

/-- The canonical residue is stationary under an appended word exactly when
that word is the chronological parity word of the shifted orbit. -/
theorem gaussCanonicalResidue_append_eq_self_iff (w0 w1 : List Bool) :
    gaussCanonicalResidue (w0 ++ w1) = gaussCanonicalResidue w0 ↔
      parityWord (acceleratedOrbit (gaussCanonicalResidue w0) w0.length)
        w1.length = w1 := by
  induction w1 using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      have hlen : w0.length ≤ (w0 ++ w).length := by simp
      have hn0lt : gaussCanonicalResidue w0 < 2 ^ (w0 ++ w).length :=
        (gaussCanonicalResidue_lt w0).trans_le
          (Nat.pow_le_pow_right (by decide) hlen)
      rw [← List.append_assoc]
      simp only [List.length_append, List.length_singleton]
      rw [parityWord_succ]
      constructor
      · intro h
        have hmod := gaussCanonicalResidue_snoc_modEq (w0 ++ w) b
        rw [h] at hmod
        have hv : gaussCanonicalResidue (w0 ++ w) = gaussCanonicalResidue w0 :=
          (hmod.eq_of_lt_of_lt hn0lt (gaussCanonicalResidue_lt (w0 ++ w))).symm
        have hstationary :
            gaussCanonicalResidue ((w0 ++ w) ++ [b]) =
              gaussCanonicalResidue (w0 ++ w) := h.trans hv.symm
        have hbit :=
          (gaussCanonicalResidue_snoc_eq_self_iff (w0 ++ w) b).mp hstationary
        apply List.append_singleton_inj.mpr
        refine ⟨ih.mp hv, ?_⟩
        rw [hv] at hbit
        simpa only [List.length_append, parityVector_add] using hbit
      · intro h
        have hparts := List.append_singleton_inj.mp h
        have hv : gaussCanonicalResidue (w0 ++ w) = gaussCanonicalResidue w0 :=
          ih.mpr hparts.1
        have hbit : parityVector (gaussCanonicalResidue (w0 ++ w))
            (w0 ++ w).length = b := by
          rw [hv]
          simpa only [List.length_append, parityVector_add] using hparts.2
        exact ((gaussCanonicalResidue_snoc_eq_self_iff (w0 ++ w) b).mpr hbit).trans hv

/-- Prefix coherence with explicit length and residue parameters. -/
theorem gaussCanonicalResidue_append_eq_iff
    (w0 w1 : List Bool) {k0 m n0 : ℕ}
    (hk0 : w0.length = k0) (hm : w1.length = m)
    (hn0 : n0 = gaussCanonicalResidue w0) :
    gaussCanonicalResidue (w0 ++ w1) = n0 ↔
      parityWord (acceleratedOrbit n0 k0) m = w1 := by
  subst k0
  subst m
  subst n0
  exact gaussCanonicalResidue_append_eq_self_iff w0 w1

end CollatzGaussClosure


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


namespace CollatzGaussClosure

/-- Gauss reconstruction computes the input modulo the word modulus, without
any binary-size hypothesis. -/
theorem gaussCanonicalResidue_parityWord_mod (n k : ℕ) :
    gaussCanonicalResidue (parityWord n k) = n % 2 ^ k := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
  · have hzero : 2 ^ k * acceleratedOrbit n k ≡ 0 [MOD 2 ^ k] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨acceleratedOrbit n k, rfl⟩
    have hrecCycle : 3 ^ cycleOdds n k * n + cycleCorrection n k ≡
        0 [MOD 2 ^ k] := by
      rw [← affine_identity n k]
      exact hzero
    have hrec : 3 ^ (List.count true (parityWord n k)) * n +
        wordCorrection (parityWord n k) ≡ 0 [MOD 2 ^ k] := by
      simpa only [cycleOdds_eq_count_true, cycleCorrection_eq_wordCorrection] using
        hrecCycle
    have hmod := ((Nat.mod_modEq n (2 ^ k)).mul_left
      (3 ^ (List.count true (parityWord n k)))).add_right
        (wordCorrection (parityWord n k))
    simpa only [parityWord_length] using hmod.trans hrec
  · simpa only [parityWord_length] using
      (Nat.mod_lt n (by positivity : 0 < 2 ^ k))

/-- Two inputs have the same length-`k` parity word exactly when they agree
modulo `2^k`. -/
theorem parityWord_eq_parityWord_iff_modEq (n m k : ℕ) :
    parityWord n k = parityWord m k ↔ n ≡ m [MOD 2 ^ k] := by
  constructor
  · intro h
    have hr := congrArg gaussCanonicalResidue h
    rw [gaussCanonicalResidue_parityWord_mod,
      gaussCanonicalResidue_parityWord_mod] at hr
    exact hr
  · intro h
    have hR : gaussCanonicalResidue (parityWord n k) =
        gaussCanonicalResidue (parityWord m k) := by
      rw [gaussCanonicalResidue_parityWord_mod,
        gaussCanonicalResidue_parityWord_mod]
      exact h
    calc
      parityWord n k =
          parityWord (gaussCanonicalResidue (parityWord n k)) k := by
        symm
        simpa only [parityWord_length] using
          parityWord_gaussCanonicalResidue (parityWord n k)
      _ = parityWord (gaussCanonicalResidue (parityWord m k)) k := by rw [hR]
      _ = parityWord m k := by
        simpa only [parityWord_length] using
          parityWord_gaussCanonicalResidue (parityWord m k)

/-- Length-`k` parity words are injective on the canonical interval. -/
theorem parityWord_injective_of_lt_two_pow {n m k : ℕ}
    (hn : n < 2 ^ k) (hm : m < 2 ^ k)
    (h : parityWord n k = parityWord m k) : n = m :=
  ((parityWord_eq_parityWord_iff_modEq n m k).mp h).eq_of_lt_of_lt hn hm

/-- The Gauss residue is the explicit canonical inverse of the parity-word
map: an arbitrary word is realized exactly by its residue's congruence class. -/
theorem parityWord_eq_iff_modEq_gaussCanonicalResidue (n : ℕ) (w : List Bool) :
    parityWord n w.length = w ↔
      n ≡ gaussCanonicalResidue w [MOD 2 ^ w.length] := by
  constructor
  · intro h
    have hr := gaussCanonicalResidue_parityWord_mod n w.length
    rw [h] at hr
    change n % 2 ^ w.length = gaussCanonicalResidue w % 2 ^ w.length
    rw [Nat.mod_eq_of_lt (gaussCanonicalResidue_lt w)]
    exact hr.symm
  · intro h
    calc
      parityWord n w.length = parityWord (gaussCanonicalResidue w) w.length :=
        (parityWord_eq_parityWord_iff_modEq n (gaussCanonicalResidue w)
          w.length).mpr h
      _ = w := parityWord_gaussCanonicalResidue w

/-- A parity word at time `j+k` splits into the prefix and the word of the
orbit at time `j`. -/
theorem parityWord_add (n j k : ℕ) :
    parityWord n (j + k) =
      parityWord n j ++ parityWord (acceleratedOrbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        parityWord n (j + (k + 1)) =
            parityWord n (j + k) ++ [parityVector n (j + k)] := by
          rw [show j + (k + 1) = (j + k) + 1 by omega, parityWord_succ]
        _ = (parityWord n j ++ parityWord (acceleratedOrbit n j) k) ++
            [parityVector n (j + k)] := by rw [ih]
        _ = parityWord n j ++ parityWord (acceleratedOrbit n j) (k + 1) := by
          simp only [parityWord_succ, ← List.append_assoc, parityVector,
            acceleratedOrbit_add]

/-- With the first block fixed, a second copy of `w` occurs exactly when the
time-`w.length` orbit returns to the Gauss residue modulo the block modulus. -/
theorem parityWord_double_iff_modEq_orbit {n : ℕ} (w : List Bool)
    (hfirst : parityWord n w.length = w) :
    parityWord n (w.length + w.length) = w ++ w ↔
      acceleratedOrbit n w.length ≡ gaussCanonicalResidue w
        [MOD 2 ^ w.length] := by
  rw [parityWord_add, hfirst, List.append_right_inj]
  exact parityWord_eq_iff_modEq_gaussCanonicalResidue
    (acceleratedOrbit n w.length) w

/-- Exact affine transport across all lifts of one parity-word residue.  The
formula is additive and uses no truncated subtraction. -/
theorem acceleratedOrbit_eq_of_parityWord {n k : ℕ} {w : List Bool}
    (hword : parityWord n k = w) :
    acceleratedOrbit n k =
      acceleratedOrbit (gaussCanonicalResidue w) k +
        3 ^ (List.count true w) * (n / 2 ^ k) := by
  have hlen : w.length = k := by
    simp only [← hword, parityWord_length]
  have hR : gaussCanonicalResidue w = n % 2 ^ k := by
    rw [← hword]
    exact gaussCanonicalResidue_parityWord_mod n k
  have hwordR : parityWord (gaussCanonicalResidue w) k = w := by
    rw [← hlen]
    exact parityWord_gaussCanonicalResidue w
  have hS : cycleOdds n k = List.count true w := by
    rw [cycleOdds_eq_count_true, hword]
  have hC : cycleCorrection n k = wordCorrection w := by
    rw [cycleCorrection_eq_wordCorrection, hword]
  have hSR : cycleOdds (gaussCanonicalResidue w) k = List.count true w := by
    rw [cycleOdds_eq_count_true, hwordR]
  have hCR : cycleCorrection (gaussCanonicalResidue w) k = wordCorrection w := by
    rw [cycleCorrection_eq_wordCorrection, hwordR]
  have hdecomp : n = gaussCanonicalResidue w + 2 ^ k * (n / 2 ^ k) := by
    calc
      n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
      _ = gaussCanonicalResidue w + 2 ^ k * (n / 2 ^ k) := by
        rw [← hR]
        ring
  have haffR : 2 ^ k * acceleratedOrbit (gaussCanonicalResidue w) k =
      3 ^ (List.count true w) * gaussCanonicalResidue w + wordCorrection w := by
    calc
      2 ^ k * acceleratedOrbit (gaussCanonicalResidue w) k =
          3 ^ cycleOdds (gaussCanonicalResidue w) k * gaussCanonicalResidue w +
            cycleCorrection (gaussCanonicalResidue w) k :=
        affine_identity (gaussCanonicalResidue w) k
      _ = 3 ^ (List.count true w) * gaussCanonicalResidue w +
          wordCorrection w := by rw [hSR, hCR]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k)
  calc
    2 ^ k * acceleratedOrbit n k =
        3 ^ cycleOdds n k * n + cycleCorrection n k := affine_identity n k
    _ = 3 ^ (List.count true w) * n + wordCorrection w := by rw [hS, hC]
    _ = 3 ^ (List.count true w) *
        (gaussCanonicalResidue w + 2 ^ k * (n / 2 ^ k)) + wordCorrection w := by
      rw [← hdecomp]
    _ = (3 ^ (List.count true w) * gaussCanonicalResidue w + wordCorrection w) +
        2 ^ k * (3 ^ (List.count true w) * (n / 2 ^ k)) := by ring
    _ = 2 ^ k * acceleratedOrbit (gaussCanonicalResidue w) k +
        2 ^ k * (3 ^ (List.count true w) * (n / 2 ^ k)) := by rw [← haffR]
    _ = 2 ^ k * (acceleratedOrbit (gaussCanonicalResidue w) k +
        3 ^ (List.count true w) * (n / 2 ^ k)) := by ring

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Small independent kernel certificate: zero has three even inputs. -/
theorem parityWord_zero_three :
    parityWord 0 3 = [false, false, false] := by decide

/-- Small independent kernel certificate: eight has the same three inputs. -/
theorem parityWord_eight_three :
    parityWord 8 3 = [false, false, false] := by decide

/-- Reconstruction at unbounded input returns the residue, not the input. -/
theorem gaussCanonicalResidue_parityWord_eight_three :
    gaussCanonicalResidue (parityWord 8 3) = 0 := by decide

/-- The unbounded injectivity strengthening is false already at depth three. -/
theorem parityWord_unbounded_injectivity_counterexample :
    parityWord 0 3 = parityWord 8 3 ∧ 0 ≠ 8 := by decide

/-- The unbounded reconstruction strengthening is false at the same input. -/
theorem not_gaussCanonicalResidue_parityWord_eq_self_unbounded :
    ¬ ∀ n k : ℕ, gaussCanonicalResidue (parityWord n k) = n := by
  intro h
  have h8 := h 8 3
  rw [gaussCanonicalResidue_parityWord_eight_three] at h8
  norm_num at h8

end CollatzGaussClosure


-- Append after the renamed Level 24 API.  No Lean/Lake invocation was made.
-- The namespace below assumes the autonomous base rename CollatzGaussClosure
-- to CollatzGaussClosure.

namespace CollatzGaussClosure

/-- A parity word at time `k + m` splits into its prefix and the word of the
time-`k` orbit. -/
theorem parityWord_add_25 (n k m : ℕ) :
    parityWord n (k + m) = parityWord n k ++ parityWord (acceleratedOrbit n k) m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hbit : parityVector n (k + m) =
          parityVector (acceleratedOrbit n k) m := by
        simpa [parityVector] using congrArg parityBit (acceleratedOrbit_add n k m)
      rw [show k + (m + 1) = (k + m) + 1 by omega,
        parityWord_succ n (k + m), ih,
        parityWord_succ (acceleratedOrbit n k) m, hbit, List.append_assoc]

/-- The correction has a subtraction-free geometric cap. -/
theorem cycleCorrection_add_two_pow_le_three_pow_25 (n k : ℕ) :
    cycleCorrection n k + 2 ^ k ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · simp only [cycleCorrection, h, ↓reduceIte, pow_succ]
        have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
        omega
      · simp only [cycleCorrection, h, ↓reduceIte, pow_succ]
        nlinarith [ih]

/-- An all-`true` parity word of length `m` forces `n + 1` to be divisible by
`2^m`.  The proof uses only the affine and Gauss congruences and coprime
cancellation; no binary-size hypothesis is needed. -/
theorem two_pow_dvd_add_one_of_parityWord_eq_replicate_true_25 {n m : ℕ}
    (hword : parityWord n m = List.replicate m true) :
    2 ^ m ∣ n + 1 := by
  have hxmod : 3 ^ cycleOdds n m * n + cycleCorrection n m ≡
      0 [MOD 2 ^ m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨acceleratedOrbit n m, (affine_identity n m).symm⟩
  rw [cycleOdds_eq_count_true, cycleCorrection_eq_wordCorrection, hword,
    List.count_replicate_self] at hxmod
  have hrmod := gaussCanonicalResidue_modEq (List.replicate m true)
  rw [List.count_replicate_self, gaussCanonicalResidue_replicate_true,
    List.length_replicate] at hrmod
  have hmul : 3 ^ m * n ≡ 3 ^ m * (2 ^ m - 1) [MOD 2 ^ m] :=
    Nat.ModEq.add_right_cancel' (wordCorrection (List.replicate m true))
      (hxmod.trans hrmod.symm)
  have hcop : Nat.gcd (2 ^ m) (3 ^ m) = 1 := by
    rw [Nat.gcd_comm]
    exact three_pow_coprime_two_pow m m
  have hmod : n ≡ 2 ^ m - 1 [MOD 2 ^ m] :=
    Nat.ModEq.cancel_left_of_coprime hcop hmul
  have hp : 0 < 2 ^ m := by positivity
  have hzero : (2 ^ m - 1) + 1 ≡ 0 [MOD 2 ^ m] := by
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.modulus_modEq_zero
  exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right 1 hmod).trans hzero)

/-- The affine identity and the additive correction cap give a coarse bound on
`orbit + 1`, with no truncated subtraction. -/
theorem two_pow_mul_orbit_add_one_le_25 (n k : ℕ) :
    2 ^ k * (acceleratedOrbit n k + 1) ≤ 3 ^ k * (n + 1) := by
  have hS : cycleOdds n k ≤ k := cycleOdds_le n k
  have hthree : 3 ^ cycleOdds n k ≤ 3 ^ k :=
    Nat.pow_le_pow_right (by decide) hS
  have hcorrection := cycleCorrection_add_two_pow_le_three_pow_25 n k
  calc
    2 ^ k * (acceleratedOrbit n k + 1) =
        3 ^ cycleOdds n k * n + (cycleCorrection n k + 2 ^ k) := by
      simp only [mul_add, mul_one, affine_identity, Nat.add_assoc]
    _ ≤ 3 ^ k * n + 3 ^ k :=
      Nat.add_le_add (Nat.mul_le_mul_right n hthree) hcorrection
    _ = 3 ^ k * (n + 1) := by rw [mul_add, mul_one]

/-- Arithmetic core of the suffix escape.  A canonical full parity word with a
sufficiently long all-`true` suffix cannot start below `2^L`. -/
theorem not_lt_two_pow_of_parityWord_append_replicate_true_25
    {n : ℕ} {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hm : k0 + L + 1 ≤ m)
    (hword : parityWord n (k0 + m) = w0 ++ List.replicate m true)
    (hn : n < 2 ^ L) : False := by
  have hcat : parityWord n k0 ++ parityWord (acceleratedOrbit n k0) m =
      w0 ++ List.replicate m true :=
    (parityWord_add_25 n k0 m).symm.trans hword
  have hlen : (parityWord n k0).length = w0.length := by simp [hw0]
  have hsuffix : parityWord (acceleratedOrbit n k0) m = List.replicate m true :=
    (List.append_inj hcat hlen).2
  have hdvd : 2 ^ m ∣ acceleratedOrbit n k0 + 1 :=
    two_pow_dvd_add_one_of_parityWord_eq_replicate_true_25 hsuffix
  have hlow : 2 ^ m ≤ acceleratedOrbit n k0 + 1 :=
    Nat.le_of_dvd (by omega) hdvd
  have hpowlow : 2 ^ (k0 + m) ≤ 2 ^ k0 * (acceleratedOrbit n k0 + 1) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hlow
  have hthree : 3 ^ k0 ≤ 2 ^ (2 * k0) := by
    calc
      3 ^ k0 ≤ 4 ^ k0 := Nat.pow_le_pow_left (by decide) k0
      _ = (2 ^ 2) ^ k0 := by norm_num
      _ = 2 ^ (2 * k0) := (pow_mul 2 2 k0).symm
  have hn1 : n + 1 ≤ 2 ^ L := by omega
  have hupper : 2 ^ k0 * (acceleratedOrbit n k0 + 1) ≤ 2 ^ (2 * k0 + L) := by
    calc
      2 ^ k0 * (acceleratedOrbit n k0 + 1) ≤ 3 ^ k0 * (n + 1) :=
        two_pow_mul_orbit_add_one_le_25 n k0
      _ ≤ 3 ^ k0 * 2 ^ L := Nat.mul_le_mul_left _ hn1
      _ ≤ 2 ^ (2 * k0) * 2 ^ L := Nat.mul_le_mul_right _ hthree
      _ = 2 ^ (2 * k0 + L) := by rw [pow_add]
  have hexponent : 2 * k0 + L < k0 + m := by omega
  have hstrict : 2 ^ (2 * k0 + L) < 2 ^ (k0 + m) :=
    Nat.pow_lt_pow_right (by decide) hexponent
  exact (not_lt_of_ge (hpowlow.trans hupper)) hstrict

/-- Sharp uniform cutoff for an arbitrary prefix followed by an all-`true`
suffix.  In particular the final residue is outside every shell below `2^L`. -/
theorem two_pow_le_gaussCanonicalResidue_append_replicate_true_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hm : k0 + L + 1 ≤ m) :
    2 ^ L ≤ gaussCanonicalResidue (w0 ++ List.replicate m true) := by
  by_contra! hn
  apply not_lt_two_pow_of_parityWord_append_replicate_true_25 hw0 hm ?_ hn
  have hword := parityWord_gaussCanonicalResidue (w0 ++ List.replicate m true)
  simpa [hw0] using hword

/-- Strong size-shell form, with a cutoff strictly smaller than the requested
Level 25 cutoff. -/
theorem gaussCanonicalResidue_append_replicate_true_size_ne_strong_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hL : 2 ≤ L) (hm : k0 + L + 1 ≤ m) :
    Nat.size (gaussCanonicalResidue (w0 ++ List.replicate m true)) ≠ L := by
  have hge := two_pow_le_gaussCanonicalResidue_append_replicate_true_25 hw0 hm
  intro hsize
  have hlt := (size_bounds hsize (by omega)).2
  exact (not_lt_of_ge hge) hlt

/-- Requested Level 25 uniform all-`true` suffix escape. -/
theorem gaussCanonicalResidue_append_replicate_true_size_ne_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hL : 2 ≤ L) (hm : 3 * k0 + L + 2 ≤ m) :
    Nat.size (gaussCanonicalResidue (w0 ++ List.replicate m true)) ≠ L := by
  apply gaussCanonicalResidue_append_replicate_true_size_ne_strong_25 hw0 hL
  omega

/-- Equivalent open-shell formulation at the stronger cutoff. -/
theorem gaussCanonicalResidue_append_replicate_true_not_mem_shell_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hm : k0 + L + 1 ≤ m) :
    ¬ (2 ^ (L - 1) ≤ gaussCanonicalResidue (w0 ++ List.replicate m true) ∧
      gaussCanonicalResidue (w0 ++ List.replicate m true) < 2 ^ L) := by
  rintro ⟨-, hlt⟩
  exact (not_lt_of_ge
    (two_pow_le_gaussCanonicalResidue_append_replicate_true_25 hw0 hm)) hlt

/-- The strengthened cutoff cannot be weakened to `m ≥ k0 + L`: at `k0 = 0`,
`L = m = 2`, the residue is `3`, whose binary size is `2`. -/
theorem audit_suffix_escape_weakening_k0_zero_L2_25 :
    gaussCanonicalResidue ([] ++ List.replicate 2 true) = 3 ∧
      Nat.size 3 = 2 ∧ (2 : ℕ) = 0 + 2 := by
  have hR : gaussCanonicalResidue (List.replicate 2 true) = 3 := by
    norm_num [gaussCanonicalResidue_replicate_true]
  rw [List.nil_append, hR]
  decide

end CollatzGaussClosure


-- Integration fragment for the autonomous Level25 file.
-- Append after the sealed Level24 Gauss API; this reopens its namespace.
-- The surrounding file owns its library header and options.

namespace CollatzGaussClosure

def periodicBlockRepeat (u : List Bool) : ℕ → List Bool
  | 0 => []
  | t + 1 => periodicBlockRepeat u t ++ u

def periodicPrefix (u : List Bool) (k : ℕ) : List Bool :=
  periodicBlockRepeat u (k / u.length) ++ u.take (k % u.length)

theorem foldl_wordNext_snd_periodic (v : List Bool) (tc : ℕ × ℕ) :
    (v.foldl wordNext tc).2 =
      3 ^ (List.count true v) * tc.2 + 2 ^ tc.1 * wordCorrection v := by
  induction v generalizing tc with
  | nil => simp [wordCorrection, wordData]
  | cons b v ih =>
      change (v.foldl wordNext (wordNext tc b)).2 =
        3 ^ (List.count true (b :: v)) * tc.2 +
          2 ^ tc.1 * (v.foldl wordNext (wordNext (0, 0) b)).2
      rw [ih (wordNext tc b), ih (wordNext (0, 0) b)]
      cases b <;> simp [wordNext, pow_succ] <;> ring

theorem wordCorrection_append_periodic (w v : List Bool) :
    wordCorrection (w ++ v) =
      3 ^ (List.count true v) * wordCorrection w +
        2 ^ w.length * wordCorrection v := by
  simp only [wordCorrection, wordData, List.foldl_append]
  rw [foldl_wordNext_snd_periodic, foldl_wordNext_fst]
  simp
  rfl

@[simp] theorem periodicBlockRepeat_nil (u : List Bool) :
    periodicBlockRepeat u 0 = [] := rfl

theorem periodicBlockRepeat_succ (u : List Bool) (t : ℕ) :
    periodicBlockRepeat u (t + 1) = periodicBlockRepeat u t ++ u := rfl

theorem periodicBlockRepeat_length (u : List Bool) :
    ∀ t : ℕ, (periodicBlockRepeat u t).length = t * u.length := by
  intro t
  induction t with
  | zero => simp [periodicBlockRepeat]
  | succ t ih => simp [periodicBlockRepeat, ih, Nat.succ_mul]

theorem periodicBlockRepeat_count (u : List Bool) :
    ∀ t : ℕ, List.count true (periodicBlockRepeat u t) =
      t * List.count true u := by
  intro t
  induction t with
  | zero => simp [periodicBlockRepeat]
  | succ t ih => simp [periodicBlockRepeat, ih, List.count_append, Nat.succ_mul]

theorem periodicBlockRepeat_correction_add (u : List Bool) (d : ℕ)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9) :
    ∀ t : ℕ, wordCorrection (periodicBlockRepeat u t) +
      d * 2 ^ (t * u.length) = d * 9 ^ t := by
  intro t
  induction t with
  | zero => simp [periodicBlockRepeat]
  | succ t ih =>
      calc
        wordCorrection (periodicBlockRepeat u (t + 1)) +
            d * 2 ^ ((t + 1) * u.length) =
          9 * wordCorrection (periodicBlockRepeat u t) +
            2 ^ (t * u.length) * (wordCorrection u + d * 2 ^ u.length) := by
              rw [periodicBlockRepeat, wordCorrection_append_periodic,
                periodicBlockRepeat_length, huCount]
              rw [Nat.succ_mul, pow_add]
              ring
        _ = 9 * wordCorrection (periodicBlockRepeat u t) +
            2 ^ (t * u.length) * (d * 9) := by rw [huCorr]
        _ = 9 * (wordCorrection (periodicBlockRepeat u t) +
            d * 2 ^ (t * u.length)) := by ring
        _ = 9 * (d * 9 ^ t) := by rw [ih]
        _ = d * 9 ^ (t + 1) := by rw [pow_succ]; ring

theorem periodicBlockRepeat_append_residue_dvd
    (u v : List Bool) (d e t : ℕ)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hv : 3 ^ (List.count true v) * d =
      wordCorrection v + 2 ^ v.length * e) :
    2 ^ (t * u.length + v.length) ∣
      gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d := by
  have hlen : (periodicBlockRepeat u t ++ v).length =
      t * u.length + v.length := by
    rw [List.length_append, periodicBlockRepeat_length]
  have hcount : List.count true (periodicBlockRepeat u t ++ v) =
      2 * t + List.count true v := by
    rw [List.count_append, periodicBlockRepeat_count, huCount]
    omega
  have hCw : wordCorrection (periodicBlockRepeat u t ++ v) =
      3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
        2 ^ (t * u.length) * wordCorrection v := by
    rw [wordCorrection_append_periodic, periodicBlockRepeat_length]
  have hCblock := periodicBlockRepeat_correction_add u d huCount huCorr t
  have hGauss := gaussCanonicalResidue_modEq (periodicBlockRepeat u t ++ v)
  rw [hlen, hcount, hCw] at hGauss
  have hH : 2 ^ (t * u.length + v.length) ∣
      3 ^ (2 * t + List.count true v) *
          gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
        (3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * wordCorrection v) :=
    Nat.modEq_zero_iff_dvd.mp hGauss
  have hthree : 3 ^ (2 * t) = 9 ^ t := by
    rw [pow_mul]
    norm_num
  have hkey :
      (3 ^ (2 * t + List.count true v) *
          gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
        (3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * wordCorrection v)) +
          2 ^ (t * u.length + v.length) * e =
        3 ^ (2 * t + List.count true v) *
          (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) := by
    calc
      (3 ^ (2 * t + List.count true v) *
          gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
        (3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * wordCorrection v)) +
          2 ^ (t * u.length + v.length) * e =
        3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) *
            (wordCorrection v + 2 ^ v.length * e) := by
              rw [pow_add]
              ring
      _ = 3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * (3 ^ (List.count true v) * d) := by rw [← hv]
      _ = 3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) *
            (wordCorrection (periodicBlockRepeat u t) +
              d * 2 ^ (t * u.length)) := by ring
      _ = 3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) * (d * 9 ^ t) := by rw [hCblock]
      _ = 3 ^ (2 * t + List.count true v) *
          (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) := by
            rw [← hthree, pow_add]
            ring
  have hX : 2 ^ (t * u.length + v.length) ∣
      3 ^ (2 * t + List.count true v) *
        (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) := by
    rw [← hkey]
    exact dvd_add hH (dvd_mul_right _ _)
  have hcop : Nat.gcd (2 ^ (t * u.length + v.length))
      (3 ^ (2 * t + List.count true v)) = 1 := by
    rw [Nat.gcd_comm]
    exact three_pow_coprime_two_pow _ _
  have hmod : 3 ^ (2 * t + List.count true v) *
        (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) ≡
      3 ^ (2 * t + List.count true v) * 0
        [MOD 2 ^ (t * u.length + v.length)] := by
    simpa using Nat.modEq_zero_iff_dvd.mpr hX
  have hdmod : gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d ≡
      0 [MOD 2 ^ (t * u.length + v.length)] := by
    have hcancel := Nat.ModEq.cancel_left_of_coprime hcop hmod
    simpa using hcancel
  exact Nat.modEq_zero_iff_dvd.mp hdmod

theorem periodicPrefix_length (u : List Bool) (hp : 0 < u.length) (k : ℕ) :
    (periodicPrefix u k).length = k := by
  have hr : k % u.length < u.length := Nat.mod_lt _ hp
  rw [periodicPrefix, List.length_append, periodicBlockRepeat_length,
    List.length_take, Nat.min_eq_left hr.le]
  exact Nat.div_add_mod' k u.length

theorem periodicPrefix_residue_dvd (u : List Bool) (d : ℕ)
    (hp : 0 < u.length)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix u k) + d := by
  have hr : k % u.length < u.length := Nat.mod_lt _ hp
  obtain ⟨e, he⟩ := hprefix (k % u.length) hr
  have hv : 3 ^ (List.count true (u.take (k % u.length))) * d =
      wordCorrection (u.take (k % u.length)) +
        2 ^ (u.take (k % u.length)).length * e := by
    rw [List.length_take, Nat.min_eq_left hr.le]
    exact he
  have h := periodicBlockRepeat_append_residue_dvd
    u (u.take (k % u.length)) d e (k / u.length) huCount huCorr hv
  rw [List.length_take, Nat.min_eq_left hr.le, Nat.div_add_mod'] at h
  exact h

theorem periodicPrefix_residue_eq_bound (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {N k : ℕ} (hN : gaussCanonicalResidue (periodicPrefix u k) = N) :
    2 ^ k ≤ N + d := by
  rw [← hN]
  exact Nat.le_of_dvd (by omega)
    (periodicPrefix_residue_dvd u d hp huCount huCorr hprefix k)

theorem periodicPrefix_residue_add_eq (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {k : ℕ} (hdk : d ≤ 2 ^ k) :
    gaussCanonicalResidue (periodicPrefix u k) + d = 2 ^ k := by
  have hlt := gaussCanonicalResidue_lt (periodicPrefix u k)
  rw [periodicPrefix_length u hp k] at hlt
  apply Nat.eq_of_dvd_of_lt_two_mul (by omega)
    (periodicPrefix_residue_dvd u d hp huCount huCorr hprefix k)
  calc
    gaussCanonicalResidue (periodicPrefix u k) + d < 2 ^ k + d :=
      Nat.add_lt_add_right hlt d
    _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hdk _
    _ = 2 * 2 ^ k := by ring

theorem periodicPrefix_residue_eq_inj (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {N j k : ℕ} (hdj : d ≤ 2 ^ j) (hdk : d ≤ 2 ^ k)
    (hj : gaussCanonicalResidue (periodicPrefix u j) = N)
    (hk : gaussCanonicalResidue (periodicPrefix u k) = N) : j = k := by
  have hj' := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdj
  have hk' := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdk
  rw [hj] at hj'
  rw [hk] at hk'
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  exact hj'.symm.trans hk'

theorem periodicPrefix_shell_escape (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {L k : ℕ} (hcut : 2 ^ L + d ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix u k) := by
  have hdk : d ≤ 2 ^ k := by
    have hL : 0 < 2 ^ L := by positivity
    omega
  have h := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdk
  omega

theorem periodicPrefix_mem_own_shell (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {k : ℕ} (hk : 1 ≤ k) (hdd : 2 * d ≤ 2 ^ k) :
    2 ^ (k - 1) ≤ gaussCanonicalResidue (periodicPrefix u k) ∧
      gaussCanonicalResidue (periodicPrefix u k) < 2 ^ k := by
  have hdk : d ≤ 2 ^ k := by omega
  have h := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdk
  have hlt := gaussCanonicalResidue_lt (periodicPrefix u k)
  rw [periodicPrefix_length u hp k] at hlt
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 2 ^ (k - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (k - 1) := by ring
  constructor <;> omega

theorem periodicPrefix_size (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {k : ℕ} (hk : 1 ≤ k) (hdd : 2 * d ≤ 2 ^ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix u k)) = k := by
  have h := periodicPrefix_mem_own_shell u d hp hd huCount huCorr hprefix hk hdd
  have hupper : Nat.size (gaussCanonicalResidue (periodicPrefix u k)) ≤ k :=
    Nat.size_le.mpr h.2
  have hlower : k - 1 < Nat.size (gaussCanonicalResidue (periodicPrefix u k)) :=
    Nat.lt_size.mpr h.1
  omega

theorem periodicBlockRepeat_isRebel (u : List Bool)
    (huCount : List.count true u = 2) (huPow : 2 ^ u.length ≤ 9) (t : ℕ) :
    IsRebelWord (periodicBlockRepeat u t) := by
  unfold IsRebelWord
  rw [periodicBlockRepeat_length, periodicBlockRepeat_count, huCount]
  calc
    2 ^ (t * u.length) = (2 ^ u.length) ^ t := by rw [Nat.mul_comm, pow_mul]
    _ ≤ 9 ^ t := Nat.pow_le_pow_left huPow t
    _ = 3 ^ (t * 2) := by rw [Nat.mul_comm, pow_mul]; norm_num

-- Finite prefix witnesses for the four requested blocks.
theorem periodicPrefixData_TT :
    ∀ r : ℕ, r < [true, true].length → ∃ e : ℕ,
      3 ^ (List.count true ([true, true].take r)) * 1 =
        wordCorrection ([true, true].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 := by simp at hr; omega
  rcases hr' with rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩

theorem periodicPrefixData_TTF :
    ∀ r : ℕ, r < [true, true, false].length → ∃ e : ℕ,
      3 ^ (List.count true ([true, true, false].take r)) * 5 =
        wordCorrection ([true, true, false].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr; omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨10, by decide⟩

theorem periodicPrefixData_TFT :
    ∀ r : ℕ, r < [true, false, true].length → ∃ e : ℕ,
      3 ^ (List.count true ([true, false, true].take r)) * 7 =
        wordCorrection ([true, false, true].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr; omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨7, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨5, by decide⟩

theorem periodicPrefixData_FTT :
    ∀ r : ℕ, r < [false, true, true].length → ∃ e : ℕ,
      3 ^ (List.count true ([false, true, true].take r)) * 10 =
        wordCorrection ([false, true, true].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr; omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨10, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩

theorem periodicPrefix_TT_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [true, true] k) + 1 :=
  periodicPrefix_residue_dvd [true, true] 1 (by decide) (by decide) (by decide)
    periodicPrefixData_TT k

theorem periodicPrefix_TTF_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [true, true, false] k) + 5 :=
  periodicPrefix_residue_dvd [true, true, false] 5 (by decide) (by decide) (by decide)
    periodicPrefixData_TTF k

theorem periodicPrefix_TFT_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [true, false, true] k) + 7 :=
  periodicPrefix_residue_dvd [true, false, true] 7 (by decide) (by decide) (by decide)
    periodicPrefixData_TFT k

theorem periodicPrefix_FTT_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [false, true, true] k) + 10 :=
  periodicPrefix_residue_dvd [false, true, true] 10 (by decide) (by decide) (by decide)
    periodicPrefixData_FTT k

theorem periodicPrefix_TT_add_one (k : ℕ) :
    gaussCanonicalResidue (periodicPrefix [true, true] k) + 1 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [true, true] 1 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TT
  have h : 0 < 2 ^ k := by positivity
  omega

theorem periodicPrefix_TTF_add_five {k : ℕ} (hk : 3 ≤ k) :
    gaussCanonicalResidue (periodicPrefix [true, true, false] k) + 5 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [true, true, false] 5 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TTF
  exact (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TFT_add_seven {k : ℕ} (hk : 3 ≤ k) :
    gaussCanonicalResidue (periodicPrefix [true, false, true] k) + 7 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [true, false, true] 7 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TFT
  exact (by decide : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_FTT_add_ten {k : ℕ} (hk : 4 ≤ k) :
    gaussCanonicalResidue (periodicPrefix [false, true, true] k) + 10 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [false, true, true] 10 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_FTT
  exact (by decide : 10 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TT_shell_escape {L k : ℕ} (hcut : 2 ^ L + 1 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [true, true] k) :=
  periodicPrefix_shell_escape [true, true] 1 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TT hcut

theorem periodicPrefix_TTF_shell_escape {L k : ℕ} (hcut : 2 ^ L + 5 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [true, true, false] k) :=
  periodicPrefix_shell_escape [true, true, false] 5 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TTF hcut

theorem periodicPrefix_TFT_shell_escape {L k : ℕ} (hcut : 2 ^ L + 7 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [true, false, true] k) :=
  periodicPrefix_shell_escape [true, false, true] 7 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TFT hcut

theorem periodicPrefix_FTT_shell_escape {L k : ℕ} (hcut : 2 ^ L + 10 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [false, true, true] k) :=
  periodicPrefix_shell_escape [false, true, true] 10 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_FTT hcut

theorem periodicPrefix_TT_size {k : ℕ} (hk : 1 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, true] k)) = k := by
  apply periodicPrefix_size [true, true] 1 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TT hk
  exact (by decide : 2 * 1 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TTF_size {k : ℕ} (hk : 4 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, true, false] k)) = k := by
  apply periodicPrefix_size [true, true, false] 5 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TTF (by omega)
  exact (by decide : 2 * 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TFT_size {k : ℕ} (hk : 4 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, false, true] k)) = k := by
  apply periodicPrefix_size [true, false, true] 7 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TFT (by omega)
  exact (by decide : 2 * 7 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_FTT_size {k : ℕ} (hk : 5 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [false, true, true] k)) = k := by
  apply periodicPrefix_size [false, true, true] 10 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_FTT (by omega)
  exact (by decide : 2 * 10 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicBlockRepeat_TT_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [true, true] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

theorem periodicBlockRepeat_TTF_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [true, true, false] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

theorem periodicBlockRepeat_TFT_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [true, false, true] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

theorem periodicBlockRepeat_FTT_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [false, true, true] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

-- Separate small-horizon certificates; these are not used above.
theorem periodic_residue_eq_of_add_eq {R N d M : ℕ}
    (hR : R + d = M) (hN : N + d = M) : R = N := by
  omega

theorem audit_periodic_TTF_k0 :
    gaussCanonicalResidue (periodicPrefix [true, true, false] 0) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, true, false] 0) (n := 0)
  · decide
  · decide

theorem audit_periodic_TTF_k1 :
    gaussCanonicalResidue (periodicPrefix [true, true, false] 1) = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, true, false] 1) (n := 1)
  · decide
  · decide

theorem audit_periodic_TTF_k2 :
    gaussCanonicalResidue (periodicPrefix [true, true, false] 2) = 3 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, true, false] 2) (n := 3)
  · decide
  · decide

theorem audit_periodic_TFT_k0 :
    gaussCanonicalResidue (periodicPrefix [true, false, true] 0) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, false, true] 0) (n := 0)
  · decide
  · decide

theorem audit_periodic_TFT_k1 :
    gaussCanonicalResidue (periodicPrefix [true, false, true] 1) = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, false, true] 1) (n := 1)
  · decide
  · decide

theorem audit_periodic_TFT_k2 :
    gaussCanonicalResidue (periodicPrefix [true, false, true] 2) = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, false, true] 2) (n := 1)
  · decide
  · decide

theorem audit_periodic_FTT_k0 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 0) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 0) (n := 0)
  · decide
  · decide

theorem audit_periodic_FTT_k1 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 1) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 1) (n := 0)
  · decide
  · decide

theorem audit_periodic_FTT_k2 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 2) = 2 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 2) (n := 2)
  · decide
  · decide

theorem audit_periodic_FTT_k3 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 3) = 6 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 3) (n := 6)
  · decide
  · decide

theorem audit_periodic_TT_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [true, true] k)) =
      [0, 1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 2047, 4095] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [true, true] 0) = 0 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 0) (by decide)
  have h1 : gaussCanonicalResidue (periodicPrefix [true, true] 1) = 1 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 1) (by decide)
  have h2 : gaussCanonicalResidue (periodicPrefix [true, true] 2) = 3 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 2) (by decide)
  have h3 : gaussCanonicalResidue (periodicPrefix [true, true] 3) = 7 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 3) (by decide)
  have h4 : gaussCanonicalResidue (periodicPrefix [true, true] 4) = 15 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 4) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [true, true] 5) = 31 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 5) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [true, true] 6) = 63 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 6) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [true, true] 7) = 127 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 7) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [true, true] 8) = 255 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 8) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [true, true] 9) = 511 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 9) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [true, true] 10) = 1023 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 10) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [true, true] 11) = 2047 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 11) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [true, true] 12) = 4095 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 12) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_TTF_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [true, true, false] k)) =
      [0, 1, 3, 3, 11, 27, 59, 123, 251, 507, 1019, 2043, 4091] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [true, true, false] 0) = 0 := by
    exact audit_periodic_TTF_k0
  have h1 : gaussCanonicalResidue (periodicPrefix [true, true, false] 1) = 1 := by
    exact audit_periodic_TTF_k1
  have h2 : gaussCanonicalResidue (periodicPrefix [true, true, false] 2) = 3 := by
    exact audit_periodic_TTF_k2
  have h3 : gaussCanonicalResidue (periodicPrefix [true, true, false] 3) = 3 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 3) (by decide)) (by decide)
  have h4 : gaussCanonicalResidue (periodicPrefix [true, true, false] 4) = 11 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 4) (by decide)) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [true, true, false] 5) = 27 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 5) (by decide)) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [true, true, false] 6) = 59 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 6) (by decide)) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [true, true, false] 7) = 123 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 7) (by decide)) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [true, true, false] 8) = 251 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 8) (by decide)) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [true, true, false] 9) = 507 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 9) (by decide)) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [true, true, false] 10) = 1019 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 10) (by decide)) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [true, true, false] 11) = 2043 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 11) (by decide)) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [true, true, false] 12) = 4091 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 12) (by decide)) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_TFT_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [true, false, true] k)) =
      [0, 1, 1, 1, 9, 25, 57, 121, 249, 505, 1017, 2041, 4089] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [true, false, true] 0) = 0 := by
    exact audit_periodic_TFT_k0
  have h1 : gaussCanonicalResidue (periodicPrefix [true, false, true] 1) = 1 := by
    exact audit_periodic_TFT_k1
  have h2 : gaussCanonicalResidue (periodicPrefix [true, false, true] 2) = 1 := by
    exact audit_periodic_TFT_k2
  have h3 : gaussCanonicalResidue (periodicPrefix [true, false, true] 3) = 1 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 3) (by decide)) (by decide)
  have h4 : gaussCanonicalResidue (periodicPrefix [true, false, true] 4) = 9 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 4) (by decide)) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [true, false, true] 5) = 25 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 5) (by decide)) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [true, false, true] 6) = 57 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 6) (by decide)) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [true, false, true] 7) = 121 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 7) (by decide)) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [true, false, true] 8) = 249 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 8) (by decide)) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [true, false, true] 9) = 505 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 9) (by decide)) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [true, false, true] 10) = 1017 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 10) (by decide)) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [true, false, true] 11) = 2041 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 11) (by decide)) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [true, false, true] 12) = 4089 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 12) (by decide)) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_FTT_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [false, true, true] k)) =
      [0, 0, 2, 6, 6, 22, 54, 118, 246, 502, 1014, 2038, 4086] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [false, true, true] 0) = 0 := by
    exact audit_periodic_FTT_k0
  have h1 : gaussCanonicalResidue (periodicPrefix [false, true, true] 1) = 0 := by
    exact audit_periodic_FTT_k1
  have h2 : gaussCanonicalResidue (periodicPrefix [false, true, true] 2) = 2 := by
    exact audit_periodic_FTT_k2
  have h3 : gaussCanonicalResidue (periodicPrefix [false, true, true] 3) = 6 := by
    exact audit_periodic_FTT_k3
  have h4 : gaussCanonicalResidue (periodicPrefix [false, true, true] 4) = 6 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 4) (by decide)) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [false, true, true] 5) = 22 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 5) (by decide)) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [false, true, true] 6) = 54 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 6) (by decide)) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [false, true, true] 7) = 118 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 7) (by decide)) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [false, true, true] 8) = 246 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 8) (by decide)) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [false, true, true] 9) = 502 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 9) (by decide)) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [false, true, true] 10) = 1014 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 10) (by decide)) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [false, true, true] 11) = 2038 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 11) (by decide)) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [false, true, true] 12) = 4086 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 12) (by decide)) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_TTF_exact_formula_k2_false :
    ¬ (gaussCanonicalResidue (periodicPrefix [true, true, false] 2) + 5 = 2 ^ 2) := by
  rw [audit_periodic_TTF_k2]
  decide

theorem audit_periodic_TFT_exact_formula_k2_false :
    ¬ (gaussCanonicalResidue (periodicPrefix [true, false, true] 2) + 7 = 2 ^ 2) := by
  rw [audit_periodic_TFT_k2]
  decide

theorem audit_periodic_FTT_exact_formula_k3_false :
    ¬ (gaussCanonicalResidue (periodicPrefix [false, true, true] 3) + 10 = 2 ^ 3) := by
  rw [audit_periodic_FTT_k3]
  decide

theorem audit_periodic_TTF_size_k3_is_two :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, true, false] 3)) = 2 := by
  have hR : gaussCanonicalResidue (periodicPrefix [true, true, false] 3) = 3 :=
    periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 3) (by decide)) (by decide)
  rw [hR]
  decide

theorem audit_periodic_TFT_size_k3_is_one :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, false, true] 3)) = 1 := by
  have hR : gaussCanonicalResidue (periodicPrefix [true, false, true] 3) = 1 :=
    periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 3) (by decide)) (by decide)
  rw [hR]
  decide

theorem audit_periodic_FTT_size_k4_is_three :
    Nat.size (gaussCanonicalResidue (periodicPrefix [false, true, true] 4)) = 3 := by
  have hR : gaussCanonicalResidue (periodicPrefix [false, true, true] 4) = 6 :=
    periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 4) (by decide)) (by decide)
  rw [hR]
  decide

theorem audit_periodic_TT_shell_at_length_eq_L :
    2 ^ (2 - 1) ≤ gaussCanonicalResidue (periodicPrefix [true, true] 2) ∧
      gaussCanonicalResidue (periodicPrefix [true, true] 2) < 2 ^ 2 := by
  have hR : gaussCanonicalResidue (periodicPrefix [true, true] 2) = 3 :=
    periodic_residue_eq_of_add_eq (periodicPrefix_TT_add_one 2) (by decide)
  rw [hR]
  decide

theorem audit_periodic_TFT_prefix_k2_not_rebel :
    ¬ IsRebelWord (periodicPrefix [true, false, true] 2) := by decide

theorem audit_periodic_FTT_prefix_k1_not_rebel :
    ¬ IsRebelWord (periodicPrefix [false, true, true] 1) := by decide

theorem audit_periodic_FTT_prefix_k2_not_rebel :
    ¬ IsRebelWord (periodicPrefix [false, true, true] 2) := by decide

end CollatzGaussClosure


-- Optional audit certificates. Append after the renamed Level24 base.
-- The surrounding file owns `import Mathlib` and its options.

namespace CollatzGaussClosure

/-- Dropping the prefix condition from arbitrary-`N` prefix coherence is
unsound: the tail condition is vacuous here, but the residue is not zero. -/
theorem audit_general_prefix_coherence_counterexample_m8 :
    gaussCanonicalResidue ([true] ++ []) ≠ 0 ∧
      parityWord (acceleratedOrbit 0 1) 0 = [] := by
  have hR : gaussCanonicalResidue ([true] : List Bool) = 1 := by
    simpa using gaussCanonicalResidue_replicate_true 1
  simp [hR]

/-- Even with empty prefix, an arbitrary noncanonical `N` cannot be recovered
from its length-one parity word. -/
theorem audit_uncano_nical_N_counterexample_m8 :
    gaussCanonicalResidue ([false] : List Bool) ≠ 2 ∧
      parityWord 2 1 = [false] := by decide

/-- The original suffix argument cannot infer prefix stationarity merely from
the identity of the final residue with `N`. -/
theorem audit_suffix_route_prefix_not_stationary_m8 :
    gaussCanonicalResidue (([] : List Bool) ++ List.replicate 2 true) = 3 ∧
      gaussCanonicalResidue ([] : List Bool) = 0 := by
  constructor
  · rw [List.nil_append, gaussCanonicalResidue_replicate_true]
    norm_num
  · exact gaussCanonicalResidue_nil

/-- The sharp suffix cutoff cannot be relaxed to `m ≥ k0 + L`: take the empty
prefix and `m = L`. This is a uniform certificate, not a finite test. -/
theorem audit_suffix_sharp_cutoff_m8 (L : ℕ) (hL : 2 ≤ L) :
    2 ^ (L - 1) ≤
        gaussCanonicalResidue (([] : List Bool) ++ List.replicate L true) ∧
      gaussCanonicalResidue (([] : List Bool) ++ List.replicate L true) < 2 ^ L ∧
        L = ([] : List Bool).length + L := by
  rw [List.nil_append, gaussCanonicalResidue_replicate_true]
  have hlt : 2 ^ (L - 1) < 2 ^ L :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : 0 < 2 ^ L := by positivity
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    calc
      2 ^ L = 2 ^ ((L - 1) + 1) := by congr 1; omega
      _ = 2 ^ (L - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (L - 1) := by ring
  have hge : 2 ^ (L - 1) ≤ 2 ^ L - 1 := by
    rw [hpow]
    have hpos' : 0 < 2 ^ (L - 1) := by positivity
    omega
  have hlt' : 2 ^ L - 1 < 2 ^ L := Nat.sub_lt hp (by decide)
  simp only [List.length_nil, Nat.zero_add]
  exact ⟨hge, hlt', True.intro⟩

/-- Repetition of `[true,false,true]` has a non-rebel proper prefix. -/
theorem audit_periodic_TFT_prefix_not_rebel_m8 :
    ¬ IsRebelWord ([true, false] : List Bool) := by decide

/-- Repetition of `[false,true,true]` already has non-rebel prefixes of lengths
one and two. -/
theorem audit_periodic_FTT_prefixes_not_rebel_m8 :
    ¬ IsRebelWord ([false] : List Bool) ∧
      ¬ IsRebelWord ([false, true] : List Bool) := by decide

/-- Full-block residues for `[true,true,false]` through depth twelve. -/
theorem audit_periodic_TTF_blocks_through_twelve_m8 :
    gaussCanonicalResidue ([true, true, false] : List Bool) = 3 ∧
    gaussCanonicalResidue
      ([true, true, false, true, true, false] : List Bool) = 59 ∧
    gaussCanonicalResidue
      ([true, true, false, true, true, false,
        true, true, false] : List Bool) = 507 ∧
    gaussCanonicalResidue
      ([true, true, false, true, true, false,
        true, true, false, true, true, false] : List Bool) = 4091 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨4, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨76, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨724, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨6556, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num

/-- Full-block residues for `[true,false,true]` through depth twelve. -/
theorem audit_periodic_TFT_blocks_through_twelve_m8 :
    gaussCanonicalResidue ([true, false, true] : List Bool) = 1 ∧
    gaussCanonicalResidue
      ([true, false, true, true, false, true] : List Bool) = 57 ∧
    gaussCanonicalResidue
      ([true, false, true, true, false, true,
        true, false, true] : List Bool) = 505 ∧
    gaussCanonicalResidue
      ([true, false, true, true, false, true,
        true, false, true, true, false, true] : List Bool) = 4089 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨2, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨74, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨722, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨6554, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num

/-- Full-block residues for `[false,true,true]` through depth twelve. -/
theorem audit_periodic_FTT_blocks_through_twelve_m8 :
    gaussCanonicalResidue ([false, true, true] : List Bool) = 6 ∧
    gaussCanonicalResidue
      ([false, true, true, false, true, true] : List Bool) = 54 ∧
    gaussCanonicalResidue
      ([false, true, true, false, true, true,
        false, true, true] : List Bool) = 502 ∧
    gaussCanonicalResidue
      ([false, true, true, false, true, true,
        false, true, true, false, true, true] : List Bool) = 4086 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨8, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨71, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨719, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨6551, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num

end CollatzGaussClosure



namespace CollatzGaussClosure

-- Append after the renamed, autonomous Level24 base, inside its namespace.
-- No declaration below asserts either asymptotic frontier.

theorem cycleOdds_add (n j k : ℕ) :
    cycleOdds n (j + k) = cycleOdds n j + cycleOdds (acceleratedOrbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show j + (k + 1) = (j + k) + 1 by omega, cycleOdds, ih,
        cycleOdds, acceleratedOrbit_add]
      omega

theorem acceleratedOrbit_one_two_mul (q : ℕ) : acceleratedOrbit 1 (2 * q) = 1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega,
        acceleratedOrbit_succ, acceleratedOrbit_succ, ih]
      simp

theorem acceleratedOrbit_one_two_mul_add_one (q : ℕ) :
    acceleratedOrbit 1 (2 * q + 1) = 2 := by
  rw [acceleratedOrbit_succ, acceleratedOrbit_one_two_mul, acceleratedStep_one]

theorem cycleOdds_one_two_mul (q : ℕ) : cycleOdds 1 (2 * q) = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      simp only [cycleOdds]
      rw [acceleratedOrbit_one_two_mul_add_one, acceleratedOrbit_one_two_mul, ih]
      norm_num [Nat.even_iff]

theorem cycleOdds_one_two_mul_add_one (q : ℕ) : cycleOdds 1 (2 * q + 1) = q + 1 := by
  rw [cycleOdds, acceleratedOrbit_one_two_mul, cycleOdds_one_two_mul]
  norm_num [Nat.even_iff]

theorem cycleOdds_one_le_div_add_one (s : ℕ) : cycleOdds 1 s ≤ s / 2 + 1 := by
  have hdiv := Nat.div_add_mod s 2
  rcases Nat.mod_two_eq_zero_or_one s with hmod | hmod
  · have heq : s = 2 * (s / 2) := by omega
    calc
      cycleOdds 1 s = cycleOdds 1 (2 * (s / 2)) := congrArg (cycleOdds 1) heq
      _ = s / 2 := cycleOdds_one_two_mul (s / 2)
      _ ≤ s / 2 + 1 := by omega
  · have heq : s = 2 * (s / 2) + 1 := by omega
    calc
      cycleOdds 1 s = cycleOdds 1 (2 * (s / 2) + 1) := congrArg (cycleOdds 1) heq
      _ ≤ s / 2 + 1 := Nat.le_of_eq (cycleOdds_one_two_mul_add_one (s / 2))

/-- The extra one in the exponent absorbs an odd tail step.  At `q = 755 + r`,
this is `729^151 * 3^r < 1024^151 * 4^r`. -/
theorem three_pow_151_add_lt_two_pow_two_mul {q : ℕ} (hq : 755 ≤ q) :
    3 ^ (151 + q) < 2 ^ (2 * q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hbase : (729 : ℕ) ^ 151 < 1024 ^ 151 :=
    Nat.pow_lt_pow_left (by norm_num) (by norm_num)
  have hfactor : (3 : ℕ) ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
  have hmul : (729 : ℕ) ^ 151 * 3 ^ r < 1024 ^ 151 * 4 ^ r :=
    Nat.mul_lt_mul_of_lt_of_le hbase hfactor (by positivity)
  calc
    3 ^ (151 + (755 + r)) = 3 ^ (906 + r) := by congr 1 ; omega
    _ = 3 ^ 906 * 3 ^ r := by rw [pow_add]
    _ = (3 ^ 6) ^ 151 * 3 ^ r := by rw [show 906 = 6 * 151 by norm_num, pow_mul]
    _ = 729 ^ 151 * 3 ^ r := by norm_num
    _ < 1024 ^ 151 * 4 ^ r := hmul
    _ = (2 ^ 10) ^ 151 * (2 ^ 2) ^ r := by norm_num
    _ = 2 ^ (10 * 151 + 2 * r) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ = 2 ^ (2 * (755 + r)) := by congr 1 ; omega

/-- Once a hitting time of at most 150 is known, time 1660 is a uniform
non-rebel cutoff.  The proof uses no finite computation beyond the sealed hit. -/
theorem nonrebel_growth_of_reachesOneWithin_150 {n k : ℕ}
    (hn : ReachesOneWithin24 n 150) (hk : 1660 ≤ k) :
    3 ^ cycleOdds n k < 2 ^ k := by
  obtain ⟨k0, hk0, hhit⟩ := hn
  have hk0k : k0 ≤ k := by omega
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk0k
  have hq : 755 ≤ s / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2 (by omega)
  have hcount : cycleOdds n (k0 + s) ≤ 151 + s / 2 := by
    rw [cycleOdds_add, hhit]
    have h0 := cycleOdds_le n k0
    have h1 := cycleOdds_one_le_div_add_one s
    omega
  have hpow : 3 ^ cycleOdds n (k0 + s) ≤ 3 ^ (151 + s / 2) :=
    Nat.pow_le_pow_right (by norm_num) hcount
  have hstrong := three_pow_151_add_lt_two_pow_two_mul hq
  have hdiv := Nat.div_add_mod s 2
  have hden : 2 ^ (2 * (s / 2)) ≤ 2 ^ (k0 + s) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact hpow.trans_lt (hstrong.trans_le hden)

/-- A strict growth inequality for the canonical residue contradicts rebellion
of the original word; no size or reconstruction hypothesis is needed. -/
theorem rebel_growth_contradiction {n k : ℕ} {ω : List Bool}
    (hword : parityWord n k = ω) (hgrowth : 3 ^ cycleOdds n k < 2 ^ k) :
    ¬ IsRebelWord ω := by
  intro hrebel
  have hcount : cycleOdds n k = List.count true ω := by
    rw [cycleOdds_eq_count_true, hword]
  have hlength : ω.length = k := by rw [← hword, parityWord_length]
  change 2 ^ ω.length ≤ 3 ^ (List.count true ω) at hrebel
  rw [hlength, ← hcount] at hrebel
  exact (Nat.not_le_of_lt hgrowth) hrebel

/-- The exact dynamic shell-tail form proposed for Level25.  This remains an
explicit open premise of the final conditional theorems. -/
abbrev FiniteSupportNonTrappingDynamic : Prop :=
  ∀ L : ℕ, 13 ≤ L → ∃ K1 : ℕ, L ≤ K1 ∧
    ∀ n : ℕ, 2 ^ (L - 1) ≤ n → n < 2 ^ L →
      ∀ k : ℕ, K1 ≤ k → 3 ^ cycleOdds n k < 2 ^ k

/-- Sealed FSNT implies the dynamic form, with the same cutoff at every shell. -/
theorem finiteSupportNonTrappingDynamic_of_nonTrapping
    (hnontrapping : FiniteSupportNonTrapping) : FiniteSupportNonTrappingDynamic := by
  intro L hL
  obtain ⟨K1, hLK1, hout⟩ := hnontrapping L (by omega)
  refine ⟨K1, hLK1, ?_⟩
  intro n hlo hhi k hk
  by_contra hnot
  have hrebel : IsRebelWord (parityWord n k) := by
    change 2 ^ (parityWord n k).length ≤ 3 ^ ((parityWord n k).count true)
    rw [parityWord_length, ← cycleOdds_eq_count_true]
    omega
  have hsizeL : Nat.size n ≤ L := Nat.size_le.mpr hhi
  have hsizek : Nat.size n ≤ k := hsizeL.trans (hLK1.trans hk)
  have hR : gaussCanonicalResidue (parityWord n k) = n :=
    gaussCanonicalResidue_parityWord hsizek
  exact (hout k hk (parityWord n k) (parityWord_length n k) hrebel)
    (by rw [hR]; exact ⟨hlo, hhi⟩)

/-- Conversely, high shells are immediate and the eleven low shells use the
sealed reachability certificate through 4096 with the uniform cutoff 1660. -/
theorem finiteSupportNonTrapping_of_dynamic
    (hdynamic : FiniteSupportNonTrappingDynamic) : FiniteSupportNonTrapping := by
  intro L hL
  by_cases h13 : 13 ≤ L
  · obtain ⟨K1, hLK1, hout⟩ := hdynamic L h13
    refine ⟨K1, hLK1, ?_⟩
    intro k hk ω hlength hrebel hshell
    have hword : parityWord (gaussCanonicalResidue ω) k = ω := by
      rw [← hlength]
      exact parityWord_gaussCanonicalResidue ω
    exact (rebel_growth_contradiction hword
      (hout (gaussCanonicalResidue ω) hshell.1 hshell.2 k hk)) hrebel
  · refine ⟨1660, by omega, ?_⟩
    intro k hk ω hlength hrebel hshell
    have hnpos : 1 ≤ gaussCanonicalResidue ω := by
      have hpow : 2 ^ 1 ≤ 2 ^ (L - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hpow
      omega
    have hnmax : gaussCanonicalResidue ω ≤ 4096 := by
      have hpow : 2 ^ L ≤ 2 ^ 12 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hpow
      omega
    have hreach := reachesOneWithin24_150_of_pos_of_le_4096 hnpos hnmax
    have hgrowth := nonrebel_growth_of_reachesOneWithin_150 hreach hk
    have hword : parityWord (gaussCanonicalResidue ω) k = ω := by
      rw [← hlength]
      exact parityWord_gaussCanonicalResidue ω
    exact (rebel_growth_contradiction hword hgrowth) hrebel

/-- Literal equivalence of the sealed frontier and its dynamic shell-tail form. -/
theorem finiteSupportNonTrapping_iff_dynamic :
    FiniteSupportNonTrapping ↔ FiniteSupportNonTrappingDynamic := by
  exact ⟨finiteSupportNonTrappingDynamic_of_nonTrapping,
    finiteSupportNonTrapping_of_dynamic⟩

/-- Dynamic-premise form of the conditional Level25 master theorem.  The
canonical `collatz_master_theorem_25` alias can retain the original FSNT premise;
this suffix avoids a duplicate declaration during fragment integration. -/
theorem collatz_master_theorem_25_of_dynamic
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  exact collatz_master_theorem_24
    (finiteSupportNonTrapping_of_dynamic hdynamic) hwindow

/-- Dynamic-premise minimal-counterexample closure under the same assumptions. -/
theorem no_minimalCounterexample_25_of_dynamic
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ¬ ∃ n : ℕ, IsMinimalCounterexample n := by
  exact no_minimalCounterexample_24
    (finiteSupportNonTrapping_of_dynamic hdynamic) hwindow

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Requested public all-true suffix escape, at the exact Level25 cutoff. -/
theorem uniform_suffix_all_true_escape {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hL : 2 ≤ L) (hm : 3 * k0 + L + 2 ≤ m) :
    Nat.size (gaussCanonicalResidue (w0 ++ List.replicate m true)) ≠ L :=
  gaussCanonicalResidue_append_replicate_true_size_ne_25 hw0 hL hm

/-- Uniform shell escape for every prefix of each requested periodic block.
The stronger divisibility argument needs no rebellion hypothesis on partial
prefixes. -/
theorem periodic_rebel_word_escape_p2_p3 (u : List Bool) (d : ℕ)
    (hu : (u = [true, true] ∧ d = 1) ∨
      (u = [true, true, false] ∧ d = 5) ∨
      (u = [true, false, true] ∧ d = 7) ∨
      (u = [false, true, true] ∧ d = 10))
    {L k : ℕ} (hcut : 2 ^ L + d ≤ 2 ^ k) :
    ¬ (2 ^ (L - 1) ≤ gaussCanonicalResidue (periodicPrefix u k) ∧
      gaussCanonicalResidue (periodicPrefix u k) < 2 ^ L) := by
  have hge : 2 ^ L ≤ gaussCanonicalResidue (periodicPrefix u k) := by
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact periodicPrefix_TT_shell_escape hcut
    · exact periodicPrefix_TTF_shell_escape hcut
    · exact periodicPrefix_TFT_shell_escape hcut
    · exact periodicPrefix_FTT_shell_escape hcut
  exact fun h => (not_lt_of_ge hge) h.2

/-- Exact elementary shell-tail equivalent of the open NonTrapping frontier. -/
theorem finiteSupportNonTrapping_iff_no_rebel_orbit :
    FiniteSupportNonTrapping ↔
      ∀ L : ℕ, 13 ≤ L → ∃ K1 : ℕ, L ≤ K1 ∧
        ∀ n : ℕ, 2 ^ (L - 1) ≤ n → n < 2 ^ L →
          ∀ k : ℕ, K1 ≤ k → 3 ^ cycleOdds n k < 2 ^ k :=
  finiteSupportNonTrapping_iff_dynamic

end CollatzGaussClosure




namespace CollatzGaussClosure

/-- Conditional Level25 master interface, directly from the elementary dynamic
frontier and the explicit no-window premise. -/
theorem collatz_master_theorem_25
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n :=
  collatz_master_theorem_25_of_dynamic hdynamic hwindow

/-- Conditional Level25 minimal-counterexample exclusion; no frontier is proved. -/
theorem no_minimalCounterexample_25
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ¬ ∃ n : ℕ, IsMinimalCounterexample n :=
  no_minimalCounterexample_25_of_dynamic hdynamic hwindow

end CollatzGaussClosure
