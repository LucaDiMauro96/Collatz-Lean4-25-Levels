/-! Direction A integration: parity-corrected even-step and telescoping laws.
    The unadjusted e-step law is explicitly refuted, not asserted. -/
@[simp] theorem popCount_zero : Nat.popCount 0 = 0 := rfl

@[simp] theorem popCount_bit (b : Bool) (n : Nat) :
    Nat.popCount (Nat.bit b n) = b.toNat + Nat.popCount n := by
  by_cases hn : n = 0
  · subst n
    cases b <;> rfl
  · rw [Nat.popCount, Nat.bits_append_bit _ _ (fun h ↦ (hn h).elim)]
    cases b <;> simp [Nat.popCount, Nat.add_comm]

/-- Appending a low bit also appends the corresponding adjacent-bit XOR. -/
theorem xor_shiftRight_one_bit (b : Bool) (n : Nat) :
    (Nat.bit b n) ^^^ ((Nat.bit b n) >>> 1) =
      Nat.bit (bne b n.bodd) (n ^^^ (n >>> 1)) := by
  induction n using Nat.binaryRec' with
  | zero => cases b <;> rfl
  | bit c n hc ih => simp

@[simp] theorem bitIslands_zero : bitIslands 0 = 0 := rfl

/-- Low-bit recurrence, also valid for the noncanonical `Nat.bit false 0`. -/
theorem bitIslands_bit (b : Bool) (n : Nat) :
    bitIslands (Nat.bit b n) = (bne b n.bodd).toNat + bitIslands n := by
  unfold bitIslands
  rw [xor_shiftRight_one_bit, popCount_bit]

@[simp] theorem popCount_two_mul (n : Nat) :
    Nat.popCount (2 * n) = Nat.popCount n := by
  simpa using popCount_bit false n

/-- Doubling adds an island transition exactly when the old low bit was one. -/
theorem bitIslands_two_mul (n : Nat) :
    bitIslands (2 * n) = n.bodd.toNat + bitIslands n := by
  simpa using bitIslands_bit false n

@[simp] theorem size_two_mul {n : Nat} (hn : n ≠ 0) :
    Nat.size (2 * n) = Nat.size n + 1 := by
  have h : Nat.bit false n ≠ 0 := by simpa using hn
  simpa [Nat.bit_val] using Nat.size_bit h

/-- Exact one-halving island law, written without truncation of a difference. -/
theorem bitIslands_two_mul_half (n : Nat) :
    bitIslands n + n % 2 = bitIslands (2 * n) := by
  rw [bitIslands_two_mul, Nat.mod_two_of_bodd]
  omega

/-- Exact one-halving potential law. Nonzeroness is necessary because `size 0 = 0`. -/
theorem barrierPotential_two_mul {n : Nat} (hn : n ≠ 0) :
    barrierPotential n + 1 + n % 2 = barrierPotential (2 * n) := by
  unfold barrierPotential
  rw [size_two_mul hn, popCount_two_mul, bitIslands_two_mul, Nat.mod_two_of_bodd]
  omega

/-- Every positive even number satisfies the parity-corrected halving law. -/
theorem barrierPotential_div_two {n : Nat} (hn : Even n) (hpos : n / 2 ≠ 0) :
    barrierPotential (n / 2) + 1 + (n / 2) % 2 = barrierPotential n := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hn
  simpa using barrierPotential_two_mul (n := m) (by simpa using hpos)

/-- Every even number satisfies the corresponding island law, including zero. -/
theorem bitIslands_div_two {n : Nat} (hn : Even n) :
    bitIslands (n / 2) + (n / 2) % 2 = bitIslands n := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hn
  simpa using bitIslands_two_mul_half m

/-- Island invariance does hold in the `0 mod 4` case. -/
theorem bitIslands_div_two_of_mod_four_eq_zero {n : Nat} (hmod : n % 4 = 0) :
    bitIslands (n / 2) = bitIslands n := by
  have heven : Even n := even_iff_two_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  have h := bitIslands_div_two heven
  have hpar : n / 2 % 2 = 0 := by omega
  omega

/-- In the `2 mod 4` case halving removes exactly one island transition. -/
theorem bitIslands_div_two_of_mod_four_eq_two {n : Nat} (hmod : n % 4 = 2) :
    bitIslands (n / 2) + 1 = bitIslands n := by
  have heven : Even n := even_iff_two_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  have h := bitIslands_div_two heven
  have hpar : n / 2 % 2 = 1 := by omega
  omega

/-- In the `0 mod 4` case the potential drops by exactly one on halving. -/
theorem barrierPotential_div_two_of_mod_four_eq_zero {n : Nat}
    (hn : n ≠ 0) (hmod : n % 4 = 0) :
    barrierPotential (n / 2) + 1 = barrierPotential n := by
  have heven : Even n := even_iff_two_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  have hpos : n / 2 ≠ 0 := by omega
  have h := barrierPotential_div_two heven hpos
  have hpar : n / 2 % 2 = 0 := by omega
  omega

/-- In the `2 mod 4` case the potential drops by exactly two on halving. -/
theorem barrierPotential_div_two_of_mod_four_eq_two {n : Nat}
    (hmod : n % 4 = 2) :
    barrierPotential (n / 2) + 2 = barrierPotential n := by
  have heven : Even n := even_iff_two_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  have hpos : n / 2 ≠ 0 := by omega
  have h := barrierPotential_div_two heven hpos
  have hpar : n / 2 % 2 = 1 := by omega
  omega

/-- The accelerated step really is halving on even inputs. -/
theorem acceleratedStep_of_even {n : Nat} (hn : Even n) : acceleratedStep n = n / 2 := by
  simp [acceleratedStep, hn]

/-- The literal universal even-step island invariance claim is false. -/
theorem not_even_step_bitIslands_invariant :
    ¬ ∀ n : Nat, Even n → bitIslands (acceleratedStep n) = bitIslands n := by
  intro h
  have h2 := h 2 (by decide)
  have hleft : bitIslands (acceleratedStep 2) = 1 := by decide
  have hright : bitIslands 2 = 2 := by decide
  omega

/-- The literal universal exact potential drop of one is false. -/
theorem not_even_step_barrierPotential_drop_one :
    ¬ ∀ n : Nat, Even n → barrierPotential (acceleratedStep n) + 1 = barrierPotential n := by
  intro h
  have h2 := h 2 (by decide)
  have hleft : barrierPotential (acceleratedStep 2) = 3 := by decide
  have hright : barrierPotential 2 = 5 := by decide
  omega

/-- A second explicit numerical certificate, at `n = 6`. -/
theorem even_step_counterexample_six :
    bitIslands (acceleratedStep 6) = 1 ∧ bitIslands 6 = 2 ∧
      barrierPotential (acceleratedStep 6) = 5 ∧ barrierPotential 6 = 7 := by
  decide

/-- After at least one division by two, the total potential drop is `e + m % 2`,
where `m` is the quotient after all `e + 1` halvings. -/
theorem barrierPotential_mul_two_pow_succ (m e : Nat) (hm : m ≠ 0) :
    barrierPotential m + (e + 1) + m % 2 = barrierPotential (m * 2 ^ (e + 1)) := by
  induction e with
  | zero =>
      simpa [pow_succ, Nat.mul_comm] using barrierPotential_two_mul hm
  | succ e ih =>
      have hpow : m * 2 ^ (e + 1) ≠ 0 := mul_ne_zero hm (pow_ne_zero _ (by decide))
      have hstep := barrierPotential_two_mul hpow
      have hpar : (m * 2 ^ (e + 1)) % 2 = 0 := by
        simp [pow_succ, Nat.mul_mod]
      rw [hpar, Nat.add_zero] at hstep
      calc
        barrierPotential m + (Nat.succ e + 1) + m % 2 =
            (barrierPotential m + (e + 1) + m % 2) + 1 := by omega
        _ = barrierPotential (m * 2 ^ (e + 1)) + 1 := by rw [ih]
        _ = barrierPotential (2 * (m * 2 ^ (e + 1))) := hstep
        _ = barrierPotential (m * 2 ^ (Nat.succ e + 1)) := by
          apply congrArg barrierPotential
          rw [show Nat.succ e + 1 = (e + 1) + 1 by omega, pow_succ]
          ring

/-- Divisibility form of the exact telescoping law. The correction is the
quotient's low bit; divisibility alone does not justify omitting it. -/
theorem barrierPotential_div_two_pow {n e : Nat} (he : 1 ≤ e)
    (hdvd : 2 ^ e ∣ n) (hm : n / 2 ^ e ≠ 0) :
    barrierPotential (n / 2 ^ e) + e + (n / 2 ^ e) % 2 = barrierPotential n := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  obtain ⟨m, rfl⟩ := hdvd
  have hdiv : 2 ^ (e + 1) * m / 2 ^ (e + 1) = m := by
    rw [Nat.mul_div_cancel_left _ (pow_pos (by decide) _)]
  rw [hdiv] at hm ⊢
  simpa [Nat.add_comm, Nat.mul_comm] using barrierPotential_mul_two_pow_succ m e hm

/-- Omitting the low-bit correction is equivalent to requiring the final
quotient to be even; no stronger or weaker parity condition is involved. -/
theorem barrierPotential_div_two_pow_uncorrected_iff {n e : Nat} (he : 1 ≤ e)
    (hdvd : 2 ^ e ∣ n) (hm : n / 2 ^ e ≠ 0) :
    barrierPotential (n / 2 ^ e) + e = barrierPotential n ↔ (n / 2 ^ e) % 2 = 0 := by
  have h := barrierPotential_div_two_pow he hdvd hm
  constructor
  · intro huncorrected
    have hlt := Nat.mod_lt (n / 2 ^ e) (by decide : 0 < 2)
    omega
  · intro hpar
    rw [hpar, Nat.add_zero] at h
    exact h

/-- At the full power-of-two valuation the quotient is odd, so the exact drop
is `e + 1`, not `e`. -/
theorem barrierPotential_div_two_pow_of_odd_quotient {n e : Nat} (he : 1 ≤ e)
    (hdvd : 2 ^ e ∣ n) (hm : n / 2 ^ e ≠ 0) (hodd : (n / 2 ^ e) % 2 = 1) :
    barrierPotential (n / 2 ^ e) + (e + 1) = barrierPotential n := by
  have h := barrierPotential_div_two_pow he hdvd hm
  omega

/-- Shifting in binary adds exactly the shift length to `size`. -/
theorem size_mul_two_pow (m e : Nat) (hm : m ≠ 0) :
    Nat.size (m * 2 ^ e) = Nat.size m + e := by
  simpa [Nat.shiftLeft_eq_mul_pow] using Nat.size_shiftLeft (m := m) hm e

/-- Binary shifting does not change the population count. -/
theorem popCount_mul_two_pow (m e : Nat) :
    Nat.popCount (m * 2 ^ e) = Nat.popCount m := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [show m * 2 ^ (e + 1) = 2 * (m * 2 ^ e) by ring, popCount_two_mul, ih]

/-- After at least one binary shift, the only added island transition is the
boundary transition determined by the original quotient's low bit. -/
theorem bitIslands_mul_two_pow_succ (m e : Nat) :
    bitIslands m + m % 2 = bitIslands (m * 2 ^ (e + 1)) := by
  induction e with
  | zero =>
      simpa [pow_succ, Nat.mul_comm] using bitIslands_two_mul_half m
  | succ e ih =>
      have hstep := bitIslands_two_mul_half (m * 2 ^ (e + 1))
      have hpar : (m * 2 ^ (e + 1)) % 2 = 0 := by
        simp [pow_succ, Nat.mul_mod]
      rw [hpar, Nat.add_zero] at hstep
      calc
        bitIslands m + m % 2 = bitIslands (m * 2 ^ (e + 1)) := ih
        _ = bitIslands (2 * (m * 2 ^ (e + 1))) := hstep
        _ = bitIslands (m * 2 ^ (Nat.succ e + 1)) := by
          apply congrArg bitIslands
          rw [show Nat.succ e + 1 = (e + 1) + 1 by omega, pow_succ]
          ring

/-- A popCount-only correction is insufficient when divisibility is removed:
at `n = 5`, `e = 1` its two sides are `7` and `8`. -/
theorem not_barrierPotential_div_two_pow_popCount_only_correction :
    ¬ ∀ n e : Nat, 1 ≤ e → n / 2 ^ e ≠ 0 →
      barrierPotential (n / 2 ^ e) + e + Nat.popCount (n % 2 ^ e) = barrierPotential n := by
  intro h
  have h51 := h 5 1 (by decide) (by decide)
  have hp2 : barrierPotential 2 = 5 := by decide
  have hp5 : barrierPotential 5 = 8 := by decide
  have hpc : Nat.popCount 1 = 1 := by decide
  norm_num at h51
  omega

/-- The unadjusted `e`-step law is already false at `n = 2`, `e = 1`,
despite both stated divisibility and size hypotheses holding. -/
theorem not_barrierPotential_div_two_pow_uncorrected :
    ¬ ∀ n e : Nat, 2 ^ e ∣ n → 2 ^ e ≤ n →
      barrierPotential (n / 2 ^ e) + e = barrierPotential n := by
  intro h
  have h21 := h 2 1 (by decide) (by decide)
  have hp1 : barrierPotential 1 = 3 := by decide
  have hp2 : barrierPotential 2 = 5 := by decide
  norm_num at h21
  omega

/-- The same obstruction persists when `1 ≤ e` is included explicitly. -/
theorem not_barrierPotential_div_two_pow_uncorrected_positive :
    ¬ ∀ n e : Nat, 1 ≤ e → 2 ^ e ∣ n → n / 2 ^ e ≠ 0 →
      barrierPotential (n / 2 ^ e) + e = barrierPotential n := by
  intro h
  have h21 := h 2 1 (by decide) (by decide) (by decide)
  have hp1 : barrierPotential 1 = 3 := by decide
  have hp2 : barrierPotential 2 = 5 := by decide
  norm_num at h21
  omega

#print axioms CollatzBarrierDynamics.bitIslands_div_two
#print axioms CollatzBarrierDynamics.bitIslands_div_two_of_mod_four_eq_zero
#print axioms CollatzBarrierDynamics.bitIslands_div_two_of_mod_four_eq_two
#print axioms CollatzBarrierDynamics.barrierPotential_div_two
#print axioms CollatzBarrierDynamics.barrierPotential_div_two_of_mod_four_eq_zero
#print axioms CollatzBarrierDynamics.barrierPotential_div_two_of_mod_four_eq_two
#print axioms CollatzBarrierDynamics.barrierPotential_mul_two_pow_succ
#print axioms CollatzBarrierDynamics.barrierPotential_div_two_pow
#print axioms CollatzBarrierDynamics.barrierPotential_div_two_pow_uncorrected_iff
#print axioms CollatzBarrierDynamics.barrierPotential_div_two_pow_of_odd_quotient
#print axioms CollatzBarrierDynamics.size_mul_two_pow
#print axioms CollatzBarrierDynamics.popCount_mul_two_pow
#print axioms CollatzBarrierDynamics.bitIslands_mul_two_pow_succ
#print axioms CollatzBarrierDynamics.not_even_step_bitIslands_invariant
#print axioms CollatzBarrierDynamics.not_even_step_barrierPotential_drop_one
#print axioms CollatzBarrierDynamics.not_barrierPotential_div_two_pow_uncorrected
#print axioms CollatzBarrierDynamics.not_barrierPotential_div_two_pow_popCount_only_correction
