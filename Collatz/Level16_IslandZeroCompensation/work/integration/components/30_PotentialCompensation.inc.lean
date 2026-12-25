/-! Exact signed potential decompositions and compensation audit.
Integrated from m1's successfully compiled direction-B component. -/

namespace Nat

@[simp] theorem popCount_zero : popCount 0 = 0 := rfl
@[simp] theorem popCount_one : popCount 1 = 1 := rfl

/-- The canonical bit list has no leading zeroes, so Hamming weight is at most
binary size.  This is also valid at zero. -/
theorem popCount_le_size (n : ℕ) : popCount n ≤ size n := by
  rw [← size_eq_bits_len]
  exact List.count_le_length

end Nat


namespace CollatzIslandCompensation

/-- Start of the Level 15 odd-run/even-run block. -/
def blockStart (r m : ℕ) : ℕ := 2 ^ r * m - 1

/-- Actual endpoint after `r` odd and `e` even accelerated steps. -/
def blockEndpoint (r e m : ℕ) : ℕ :=
  acceleratedOrbit (blockStart r m) (r + e)

/-- The sixteen Level 15 growth multipliers, copied exactly. -/
def smallBlockGrowthWitness : Nat → Nat → Nat
  | 1, 1 => 25
  | 1, 2 => 227
  | 1, 3 => 6371
  | 1, 4 => 116507
  | 2, 1 => 1
  | 2, 2 => 33
  | 2, 3 => 97
  | 2, 4 => 4873
  | 3, 1 => 1
  | 3, 2 => 63
  | 3, 3 => 259
  | 3, 4 => 771
  | 4, 1 => 1
  | 4, 2 => 1
  | 4, 3 => 1
  | 4, 4 => 65
  | _, _ => 0

/-- Signed change of a statistic, always endpoint minus start. -/
def sizeChange (a b : ℕ) : ℤ := (Nat.size b : ℤ) - (Nat.size a : ℤ)
def popCountChange (a b : ℕ) : ℤ := (Nat.popCount b : ℤ) - (Nat.popCount a : ℤ)
def zeroBitsChange (a b : ℕ) : ℤ := (zeroBits b : ℤ) - (zeroBits a : ℤ)
def bitIslandsChange (a b : ℕ) : ℤ := (bitIslands b : ℤ) - (bitIslands a : ℤ)

/-- Signed change of `barrierPotential`. -/
def barrierPotentialChange (a b : ℕ) : ℤ :=
  (barrierPotential b : ℤ) - (barrierPotential a : ℤ)

/-- Signed change of `regPotential`. -/
def regPotentialChange (w a b : ℕ) : ℤ :=
  (regPotential w b : ℤ) - (regPotential w a : ℤ)

/-- Signed Level 15 block change. -/
def blockPotentialChange (r e m : ℕ) : ℤ :=
  barrierPotentialChange (blockStart r m) (blockEndpoint r e m)

/-- Signed regularized block change. -/
def blockRegPotentialChange (w r e m : ℕ) : ℤ :=
  regPotentialChange w (blockStart r m) (blockEndpoint r e m)

@[simp] theorem zeroBits_add_popCount (n : ℕ) :
    zeroBits n + Nat.popCount n = Nat.size n := by
  exact Nat.sub_add_cancel (Nat.popCount_le_size n)

/-- Exact signed size/popcount/island decomposition. -/
theorem barrierPotentialChange_eq (a b : ℕ) :
    barrierPotentialChange a b =
      sizeChange a b + popCountChange a b + bitIslandsChange a b := by
  simp only [barrierPotentialChange, barrierPotential, sizeChange, popCountChange,
    bitIslandsChange, Nat.cast_add]
  ring

/-- Exact signed decomposition of the regularized potential. -/
theorem regPotentialChange_eq (w a b : ℕ) :
    regPotentialChange w a b =
      (w : ℤ) * sizeChange a b + 2 * popCountChange a b + bitIslandsChange a b := by
  simp only [regPotentialChange, regPotential, sizeChange, popCountChange,
    bitIslandsChange, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Signed size change is exactly signed zero change plus signed Hamming-weight
change.  There is no truncation because `popCount ≤ size`. -/
theorem sizeChange_eq_zeroBitsChange_add_popCountChange (a b : ℕ) :
    sizeChange a b = zeroBitsChange a b + popCountChange a b := by
  have ha : (zeroBits a : ℤ) + (Nat.popCount a : ℤ) = (Nat.size a : ℤ) := by
    exact_mod_cast zeroBits_add_popCount a
  have hb : (zeroBits b : ℤ) + (Nat.popCount b : ℤ) = (Nat.size b : ℤ) := by
    exact_mod_cast zeroBits_add_popCount b
  simp only [sizeChange, zeroBitsChange, popCountChange]
  linear_combination ha - hb

/-- Exact valid replacement for the alleged compensation law.  A change in
islands is balanced by zeroes *and twice* the Hamming-weight change. -/
theorem barrierPotentialChange_zero_pop (a b : ℕ) :
    barrierPotentialChange a b =
      zeroBitsChange a b + 2 * popCountChange a b + bitIslandsChange a b := by
  rw [barrierPotentialChange_eq, sizeChange_eq_zeroBitsChange_add_popCountChange]
  ring

/-- The corresponding exact regularized balance. -/
theorem regPotentialChange_zero_pop (w a b : ℕ) :
    regPotentialChange w a b =
      (w : ℤ) * zeroBitsChange a b + ((w : ℤ) + 2) * popCountChange a b +
        bitIslandsChange a b := by
  rw [regPotentialChange_eq, sizeChange_eq_zeroBitsChange_add_popCountChange]
  ring

/-- If islands increase by exactly two, this identity--not a universal
`zeroBits` increase--is the exact compensation equation. -/
theorem barrierPotentialChange_of_islands_plus_two {a b : ℕ}
    (h : bitIslandsChange a b = 2) :
    barrierPotentialChange a b = zeroBitsChange a b + 2 * popCountChange a b + 2 := by
  rw [barrierPotentialChange_zero_pop, h]

/-- Regularized form of the exact `+2` island balance. -/
theorem regPotentialChange_of_islands_plus_two (w : ℕ) {a b : ℕ}
    (h : bitIslandsChange a b = 2) :
    regPotentialChange w a b =
      (w : ℤ) * zeroBitsChange a b + ((w : ℤ) + 2) * popCountChange a b + 2 := by
  rw [regPotentialChange_zero_pop, h]

/-- Exact growth criterion when islands increase by two. -/
theorem barrierPotential_growth_iff_of_islands_plus_two {a b : ℕ}
    (h : bitIslandsChange a b = 2) :
    0 < barrierPotentialChange a b ↔ -2 < zeroBitsChange a b + 2 * popCountChange a b := by
  rw [barrierPotentialChange_of_islands_plus_two h]
  omega

/-- Exact regularized growth criterion when islands increase by two. -/
theorem regPotential_growth_iff_of_islands_plus_two (w : ℕ) {a b : ℕ}
    (h : bitIslandsChange a b = 2) :
    0 < regPotentialChange w a b ↔
      -2 < (w : ℤ) * zeroBitsChange a b + ((w : ℤ) + 2) * popCountChange a b := by
  rw [regPotentialChange_of_islands_plus_two w h]
  omega

/-- The requested universal one-step law. -/
def RequestedOneStepIslandZeroCompensation : Prop :=
  ∀ n : ℕ, bitIslands (acceleratedStep n) = bitIslands n + 2 →
    zeroBits n + 1 ≤ zeroBits (acceleratedStep n)

/-- The same assertion applied to arbitrary Level 15 block endpoints. -/
def RequestedBlockIslandZeroCompensation : Prop :=
  ∀ r e m : ℕ,
    bitIslands (blockEndpoint r e m) = bitIslands (blockStart r m) + 2 →
      zeroBits (blockStart r m) + 1 ≤ zeroBits (blockEndpoint r e m)

/-- The assertion restricted to the sixteen Level 15 growth witnesses. -/
def RequestedGrowthWitnessIslandZeroCompensation : Prop :=
  ∀ r e : ℕ, 1 ≤ r → r ≤ 4 → 1 ≤ e → e ≤ 4 →
    let m := smallBlockGrowthWitness r e
    bitIslands (blockEndpoint r e m) = bitIslands (blockStart r m) + 2 →
      zeroBits (blockStart r m) + 1 ≤ zeroBits (blockEndpoint r e m)

/-- Full canonical data for the primary one-step counterexample. -/
theorem counterexample_35_53 :
    acceleratedStep 35 = 53 ∧
      Nat.size 35 = 6 ∧ Nat.size 53 = 6 ∧
      Nat.popCount 35 = 3 ∧ Nat.popCount 53 = 4 ∧
      bitIslands 35 = 3 ∧ bitIslands 53 = 5 ∧
      zeroBits 35 = 3 ∧ zeroBits 53 = 2 ∧
      barrierPotential 35 = 12 ∧ barrierPotential 53 = 15 ∧
      regPotential 3 35 = 27 ∧ regPotential 3 53 = 31 := by
  decide

/-- A stronger exact predicate: islands increase by two while zeroes decrease
by exactly one in one accelerated step. -/
def OneStepPlusTwoCompensationFailure (n : ℕ) : Prop :=
  bitIslands (acceleratedStep n) = bitIslands n + 2 ∧
    zeroBits (acceleratedStep n) + 1 = zeroBits n

/-- All six advertised early examples have the same exact failure pattern. -/
theorem oneStep_counterexample_family :
    OneStepPlusTwoCompensationFailure 35 ∧
      OneStepPlusTwoCompensationFailure 67 ∧
      OneStepPlusTwoCompensationFailure 71 ∧
      OneStepPlusTwoCompensationFailure 131 ∧
      OneStepPlusTwoCompensationFailure 135 ∧
      OneStepPlusTwoCompensationFailure 143 := by
  unfold OneStepPlusTwoCompensationFailure
  decide

/-- The literal universal one-step compensation claim is false. -/
theorem requestedOneStepIslandZeroCompensation_refuted :
    ¬ RequestedOneStepIslandZeroCompensation := by
  intro h
  have hnot : ¬ zeroBits 35 + 1 ≤ zeroBits (acceleratedStep 35) := by decide
  exact hnot (h 35 (by decide))

/-- The block-endpoint version is already false at the first growth witness. -/
theorem requestedBlockIslandZeroCompensation_refuted :
    ¬ RequestedBlockIslandZeroCompensation := by
  intro h
  have hnot : ¬ zeroBits (blockStart 1 25) + 1 ≤ zeroBits (blockEndpoint 1 1 25) := by
    decide
  exact hnot (h 1 1 25 (by decide))

/-- All sixteen growth witnesses have their exact claimed block endpoints. -/
theorem smallBlockGrowthWitness_orbit {r e : ℕ}
    (hr0 : 1 ≤ r) (hr : r ≤ 4) (he0 : 1 ≤ e) (he : e ≤ 4) :
    let m := smallBlockGrowthWitness r e
    blockEndpoint r e m = (3 ^ r * m - 1) / 2 ^ e := by
  interval_cases r <;> interval_cases e <;> decide

/-- All sixteen copied values are indeed growth witnesses for the exact signed
barrier change. -/
theorem smallBlockGrowthWitness_growth {r e : ℕ}
    (hr0 : 1 ≤ r) (hr : r ≤ 4) (he0 : 1 ≤ e) (he : e ≤ 4) :
    0 < blockPotentialChange r e (smallBlockGrowthWitness r e) := by
  interval_cases r <;> interval_cases e <;> decide

/-- Among the sixteen block endpoints, exactly three have island change `+2`. -/
theorem growthWitness_plusTwo_cases {r e : ℕ}
    (hr0 : 1 ≤ r) (hr : r ≤ 4) (he0 : 1 ≤ e) (he : e ≤ 4) :
    (bitIslands (blockEndpoint r e (smallBlockGrowthWitness r e)) =
      bitIslands (blockStart r (smallBlockGrowthWitness r e)) + 2) ↔
      ((r = 1 ∧ e = 1) ∨ (r = 2 ∧ e = 3) ∨ (r = 3 ∧ e = 1)) := by
  interval_cases r <;> interval_cases e <;> decide

/-- Outcomes in those exact three cases: zeroes stay fixed, decrease by three,
or increase by one, respectively.  Thus two of the three violate compensation. -/
theorem growthWitness_plusTwo_zero_outcomes :
    zeroBits (blockEndpoint 1 1 25) = zeroBits (blockStart 1 25) ∧
      zeroBits (blockEndpoint 2 3 97) + 3 = zeroBits (blockStart 2 97) ∧
      zeroBits (blockEndpoint 3 1 1) = zeroBits (blockStart 3 1) + 1 := by
  decide

/-- Restricting the false law to the sixteen growth witnesses does not save it. -/
theorem requestedGrowthWitnessIslandZeroCompensation_refuted :
    ¬ RequestedGrowthWitnessIslandZeroCompensation := by
  intro h
  have hnot : ¬ zeroBits (blockStart 1 25) + 1 ≤ zeroBits (blockEndpoint 1 1 25) := by
    decide
  exact hnot (h 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))

/-- Actual canonical data for the named `(r,e,m)=(1,4,116507)` growth case.
These values also agree with Level 15's signed `blockPotentialChange = +1`. -/
theorem named_growth_case_actual :
    blockStart 1 116507 = 233013 ∧ blockEndpoint 1 4 116507 = 21845 ∧
      Nat.size 233013 = 18 ∧ Nat.size 21845 = 15 ∧
      Nat.popCount 233013 = 10 ∧ Nat.popCount 21845 = 8 ∧
      bitIslands 233013 = 9 ∧ bitIslands 21845 = 15 ∧
      zeroBits 233013 = 8 ∧ zeroBits 21845 = 7 ∧
      barrierPotential 233013 = 37 ∧ barrierPotential 21845 = 38 ∧
      regPotential 3 233013 = 83 ∧ regPotential 3 21845 = 76 ∧
      blockPotentialChange 1 4 116507 = 1 ∧
      blockRegPotentialChange 3 1 4 116507 = -7 := by
  decide

/-- The alternative numerical values circulated for the named case are not the
values of the canonical definitions. -/
theorem named_growth_case_alleged_values_refuted :
    ¬ (bitIslands 233013 = 7 ∧ bitIslands 21845 = 17 ∧
      zeroBits 233013 = 7 ∧ zeroBits 21845 = 9 ∧
      barrierPotential 233013 = 34 ∧ barrierPotential 21845 = 44 ∧
      regPotential 3 233013 = 78 ∧ regPotential 3 21845 = 89) := by
  decide

/-- Exact block decomposition in `Int`. -/
theorem blockPotentialChange_decomposition (r e m : ℕ) :
    blockPotentialChange r e m =
      sizeChange (blockStart r m) (blockEndpoint r e m) +
        popCountChange (blockStart r m) (blockEndpoint r e m) +
        bitIslandsChange (blockStart r m) (blockEndpoint r e m) := by
  exact barrierPotentialChange_eq _ _

/-- Exact block decomposition exposing zeroes and Hamming weight. -/
theorem blockPotentialChange_zero_pop_decomposition (r e m : ℕ) :
    blockPotentialChange r e m =
      zeroBitsChange (blockStart r m) (blockEndpoint r e m) +
        2 * popCountChange (blockStart r m) (blockEndpoint r e m) +
        bitIslandsChange (blockStart r m) (blockEndpoint r e m) := by
  exact barrierPotentialChange_zero_pop _ _

/-- Exact regularized block decomposition exposing zeroes and Hamming weight. -/
theorem blockRegPotentialChange_zero_pop_decomposition (w r e m : ℕ) :
    blockRegPotentialChange w r e m =
      (w : ℤ) * zeroBitsChange (blockStart r m) (blockEndpoint r e m) +
        ((w : ℤ) + 2) * popCountChange (blockStart r m) (blockEndpoint r e m) +
        bitIslandsChange (blockStart r m) (blockEndpoint r e m) := by
  exact regPotentialChange_zero_pop _ _ _

#print axioms Nat.popCount_le_size
#print axioms CollatzIslandCompensation.zeroBits_add_popCount


end CollatzIslandCompensation
