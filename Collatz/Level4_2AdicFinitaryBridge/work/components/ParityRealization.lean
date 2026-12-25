import PeriodicBridge

/-!
# Parity realization of an integer affine periodic point

A prescribed branch can differ from the actual parity of an integer.  If it
does, the result has an odd numerator and even denominator.  Every subsequent
prescribed branch preserves this form.  Consequently an affine orbit whose
endpoint is again an integer can never have taken a wrong parity branch.
-/

set_option warningAsError true

namespace CollatzFinitaryBridge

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
