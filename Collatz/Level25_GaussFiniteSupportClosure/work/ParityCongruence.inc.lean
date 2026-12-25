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
