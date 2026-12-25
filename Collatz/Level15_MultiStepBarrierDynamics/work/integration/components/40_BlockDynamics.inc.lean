/-! Direction C integration: exact odd/even accelerated-orbit blocks.
    Includes signed Int balance and the checked sixteen-row residue table. -/
lemma acceleratedOrbit_step_head (n k : Nat) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

/-- Iteration addition is supplied by the conditional-closure component. -/

lemma acceleratedOrbit_fixed_zero (k : Nat) : acceleratedOrbit 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [acceleratedOrbit_succ, ih]
      decide

private lemma acceleratedStep_oddRun_aux (r m : Nat) :
    acceleratedStep (2 ^ (r + 1) * m - 1) = 2 ^ r * (3 * m) - 1 := by
  by_cases hm : m = 0
  · subst m
    simp [acceleratedStep]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hA : 0 < 2 ^ r * m := Nat.mul_pos (Nat.two_pow_pos r) hmpos
    have hinput : 2 ^ (r + 1) * m - 1 = 2 * (2 ^ r * m) - 1 := by
      congr 1
      rw [pow_succ]
      ring
    rw [hinput]
    have hodd : ¬ Even (2 * (2 ^ r * m) - 1) := by
      intro heven
      rcases heven with ⟨k, hk⟩
      omega
    rw [acceleratedStep, if_neg hodd]
    have hfactor : 2 ^ r * (3 * m) = 3 * (2 ^ r * m) := by ring
    rw [hfactor]
    omega

/-- The `r`-step orbit formula associated with a run of `r` odd steps.
No parity hypothesis on `m` is needed.  At `m = 0` both endpoints are the
truncated natural zero, rather than a genuine odd run. -/
theorem acceleratedOrbit_odd_run : ∀ (r m : Nat),
    acceleratedOrbit (2 ^ r * m - 1) r = 3 ^ r * m - 1
  | 0, m => by rfl
  | r + 1, m => by
      rw [acceleratedOrbit_step_head, acceleratedStep_oddRun_aux,
        acceleratedOrbit_odd_run r (3 * m)]
      congr 1
      rw [pow_succ]
      ring

private lemma acceleratedStep_two_pow_succ_mul (e k : Nat) :
    acceleratedStep (2 ^ (e + 1) * k) = 2 ^ e * k := by
  have heven : Even (2 ^ (e + 1) * k) := by
    refine ⟨2 ^ e * k, ?_⟩
    rw [pow_succ]
    ring
  rw [acceleratedStep, if_pos heven, pow_succ]
  calc
    2 ^ e * 2 * k / 2 = 2 * (2 ^ e * k) / 2 := by congr 1; ring
    _ = 2 ^ e * k := Nat.mul_div_cancel_left _ (by decide)

/-- An exactly divisible power-of-two block gives one even step per factor. -/
theorem acceleratedOrbit_two_pow_mul : ∀ (e k : Nat),
    acceleratedOrbit (2 ^ e * k) e = k
  | 0, k => by simp [acceleratedOrbit]
  | e + 1, k => by
      rw [acceleratedOrbit_step_head, acceleratedStep_two_pow_succ_mul,
        acceleratedOrbit_two_pow_mul e k]

/-- The odd-run block followed by the power-of-two even block, with the exact
divisibility hypothesis needed for the latter. -/
theorem acceleratedOrbit_odd_then_even (r e m : Nat)
    (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    acceleratedOrbit (2 ^ r * m - 1) (r + e) = (3 ^ r * m - 1) / 2 ^ e := by
  rw [acceleratedOrbit_add, acceleratedOrbit_odd_run]
  rcases hdiv with ⟨k, hk⟩
  rw [hk, Nat.mul_div_cancel_left k (Nat.two_pow_pos e)]
  exact acceleratedOrbit_two_pow_mul e k

/-- Signed change of `barrierPotential` at the actual block endpoint. -/
def blockPotentialChange (r e m : Nat) : Int :=
  (barrierPotential (acceleratedOrbit (2 ^ r * m - 1) (r + e)) : Int) -
    (barrierPotential (2 ^ r * m - 1) : Int)

/-- Explicit signed right-hand side for the block potential balance. -/
def blockPotentialDifferenceFormula (r e m : Nat) : Int :=
  let n := 3 ^ r * m - 1
  (barrierPotential n : Int) - (barrierPotential (m - 1) : Int) -
    (2 * (r : Int) + (e : Int) + 1 + (((n / 2 ^ e) % 2 : Nat) : Int))

/-- Exact potential difference, using the corrected final-quotient parity.
All differences in the statement are in `Int`, never truncated `Nat` differences. -/
theorem blockPotentialChange_eq {r e m : Nat}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hm : Odd m) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    blockPotentialChange r e m = blockPotentialDifferenceFormula r e m := by
  have hmpos : 0 < m := by
    have hmod := Nat.odd_iff.mp hm
    omega
  have hthree : 3 ≤ 3 ^ r := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_comm, pow_succ]
    have hp : 0 < 3 ^ k := pow_pos (by decide) k
    omega
  have hprod : 3 ≤ 3 ^ r * m := by nlinarith
  have hnpos : 0 < 3 ^ r * m - 1 := by omega
  have hqpos : 0 < (3 ^ r * m - 1) / 2 ^ e :=
    Nat.div_pos (Nat.le_of_dvd hnpos hdiv) (Nat.two_pow_pos e)
  have hqne : (3 ^ r * m - 1) / 2 ^ e ≠ 0 := by omega
  have hstart := barrierPotential_odd_run hr hm
  have heven := barrierPotential_div_two_pow he hdiv hqne
  have horbit := acceleratedOrbit_odd_then_even r e m hdiv
  simp only [blockPotentialChange, blockPotentialDifferenceFormula]
  rw [horbit, hstart]
  have hevenInt := congrArg (fun n : Nat => (n : Int)) heven
  push_cast at hevenInt ⊢
  linear_combination hevenInt

/-- Exact growth/zero/drop test.  In particular, the final quotient parity is
part of the threshold rather than being silently discarded. -/
theorem blockPotentialChange_sign {r e m : Nat}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hm : Odd m) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    let n := 3 ^ r * m - 1
    let threshold := 2 * (r : Int) + (e : Int) + 1 + (((n / 2 ^ e) % 2 : Nat) : Int)
    let change := (barrierPotential n : Int) - (barrierPotential (m - 1) : Int)
    (0 < blockPotentialChange r e m ↔ threshold < change) ∧
      (blockPotentialChange r e m = 0 ↔ threshold = change) ∧
      (blockPotentialChange r e m < 0 ↔ change < threshold) := by
  rw [blockPotentialChange_eq hr he hm hdiv]
  simp only [blockPotentialDifferenceFormula]
  omega

/-- Exact signed value balance across a block.  The natural-number equation
`hq` records divisibility without truncation; all displayed differences in
the conclusion are differences in `Int`. -/
theorem scaled_block_difference (r e m q : Nat) (hm : 0 < m)
    (hq : 2 ^ e * q = 3 ^ r * m - 1) :
    (2 ^ e : Int) * ((q : Int) - ((2 ^ r * m - 1 : Nat) : Int)) =
      ((3 ^ r : Int) - (2 ^ e : Int) * (2 ^ r : Int)) * (m : Int) +
        ((2 ^ e : Int) - 1) := by
  have htwo : 1 ≤ 2 ^ r * m := Nat.mul_pos (Nat.two_pow_pos r) hm
  have hthree : 1 ≤ 3 ^ r * m := Nat.mul_pos (pow_pos (by decide) r) hm
  have hstart : ((2 ^ r * m - 1 : Nat) : Int) =
      (2 ^ r : Int) * (m : Int) - 1 := by
    rw [Nat.cast_sub htwo]
    push_cast
    ring
  have hqInt : (2 ^ e : Int) * (q : Int) = (3 ^ r : Int) * (m : Int) - 1 := by
    have hq' := congrArg (fun n : Nat => (n : Int)) hq
    rw [Nat.cast_mul, Nat.cast_sub hthree] at hq'
    push_cast at hq'
    exact hq'
  rw [hstart]
  linear_combination hqInt

/-- Signed difference for the actual accelerated-orbit endpoint. -/
theorem acceleratedOrbit_odd_then_even_scaled_difference (r e m : Nat)
    (hm : 0 < m) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    (2 ^ e : Int) *
        ((acceleratedOrbit (2 ^ r * m - 1) (r + e) : Int) -
          ((2 ^ r * m - 1 : Nat) : Int)) =
      ((3 ^ r : Int) - (2 ^ e : Int) * (2 ^ r : Int)) * (m : Int) +
        ((2 ^ e : Int) - 1) := by
  rw [acceleratedOrbit_odd_then_even r e m hdiv]
  exact scaled_block_difference r e m _ hm (Nat.mul_div_cancel' hdiv)

/-- The unique residue class modulo `2^e` giving the requested even block,
for each `1 ≤ r,e ≤ 4`.  The default zero is outside that finite table. -/
def smallBlockResidue : Nat → Nat → Nat
  | 1, 1 => 1
  | 1, 2 => 3
  | 1, 3 => 3
  | 1, 4 => 11
  | 2, 1 => 1
  | 2, 2 => 1
  | 2, 3 => 1
  | 2, 4 => 9
  | 3, 1 => 1
  | 3, 2 => 3
  | 3, 3 => 3
  | 3, 4 => 3
  | 4, 1 => 1
  | 4, 2 => 1
  | 4, 3 => 1
  | 4, 4 => 1
  | _, _ => 0

/-- The sixteen explicit rows, as `(r,e,modulus,residue)`. -/
def smallBlockTable : List (Nat × Nat × Nat × Nat) :=
  [(1, 1, 2, 1), (1, 2, 4, 3), (1, 3, 8, 3), (1, 4, 16, 11),
   (2, 1, 2, 1), (2, 2, 4, 1), (2, 3, 8, 1), (2, 4, 16, 9),
   (3, 1, 2, 1), (3, 2, 4, 3), (3, 3, 8, 3), (3, 4, 16, 3),
   (4, 1, 2, 1), (4, 2, 4, 1), (4, 3, 8, 1), (4, 4, 16, 1)]

lemma smallBlockTable_length : smallBlockTable.length = 16 := by
  decide

/-- Every displayed row has the claimed bounds, modulus and residue. -/
theorem smallBlockTable_valid : ∀ row ∈ smallBlockTable,
    1 ≤ row.1 ∧ row.1 ≤ 4 ∧ 1 ≤ row.2.1 ∧ row.2.1 ≤ 4 ∧
      row.2.2.1 = 2 ^ row.2.1 ∧
      row.2.2.2 = smallBlockResidue row.1 row.2.1 := by
  decide

/-- The displayed rows cover every pair in the requested finite range. -/
theorem smallBlockTable_complete {r e : Nat}
    (hr0 : 1 ≤ r) (hr : r ≤ 4) (he0 : 1 ≤ e) (he : e ≤ 4) :
    (r, e, 2 ^ e, smallBlockResidue r e) ∈ smallBlockTable := by
  interval_cases r <;> interval_cases e <;> decide

/-- Exhaustive local-residue classification for all sixteen small blocks.
Positivity excludes the truncated-subtraction anomaly at `m = 0`. -/
theorem smallBlock_dvd_iff_residue {r e m : Nat}
    (hr0 : 1 ≤ r) (hr : r ≤ 4) (he0 : 1 ≤ e) (he : e ≤ 4) (hm : 0 < m) :
    2 ^ e ∣ 3 ^ r * m - 1 ↔ m % 2 ^ e = smallBlockResidue r e := by
  interval_cases r <;> interval_cases e <;>
    norm_num [smallBlockResidue, Nat.dvd_iff_mod_eq_zero] at * <;>
    omega

/-- When a small block's explicit local residue holds, its exact orbit follows.
The preceding iff supplies the converse divisibility direction; no bounded
enumeration of `m` is involved. -/
theorem acceleratedOrbit_smallBlock {r e m : Nat}
    (hr0 : 1 ≤ r) (hr : r ≤ 4) (he0 : 1 ≤ e) (he : e ≤ 4) (hm : 0 < m)
    (hres : m % 2 ^ e = smallBlockResidue r e) :
    acceleratedOrbit (2 ^ r * m - 1) (r + e) = (3 ^ r * m - 1) / 2 ^ e := by
  exact acceleratedOrbit_odd_then_even r e m
    ((smallBlock_dvd_iff_residue hr0 hr he0 he hm).2 hres)

/-- Positive odd drop witnesses, one for each small divisibility residue. -/
def smallBlockDropWitness : Nat → Nat → Nat
  | 1, 1 => 3
  | 1, 2 => 3
  | 1, 3 => 3
  | 1, 4 => 11
  | 2, 1 => 7
  | 2, 2 => 5
  | 2, 3 => 1
  | 2, 4 => 9
  | 3, 1 => 19
  | 3, 2 => 3
  | 3, 3 => 3
  | 3, 4 => 3
  | 4, 1 => 19
  | 4, 2 => 13
  | 4, 3 => 41
  | 4, 4 => 1
  | _, _ => 0

/-- Positive odd zero-change witnesses for the same sixteen residues. -/
def smallBlockZeroWitness : Nat → Nat → Nat
  | 1, 1 => 1
  | 1, 2 => 199
  | 1, 3 => 1827
  | 1, 4 => 58251
  | 2, 1 => 3
  | 2, 2 => 1
  | 2, 3 => 33
  | 2, 4 => 777
  | 3, 1 => 3
  | 3, 2 => 7
  | 3, 3 => 131
  | 3, 4 => 259
  | 4, 1 => 23
  | 4, 2 => 41
  | 4, 3 => 25
  | 4, 4 => 17
  | _, _ => 0

/-- Positive odd growth witnesses for the same sixteen residues. -/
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

/-- Exhaustive potential-sign classification of the sixteen valid residues:
each one admits an odd positive drop, zero-change, and growth multiplier.
Thus the divisibility residue alone cannot determine the potential sign. -/
theorem smallBlock_residue_all_potential_signs {r e : Nat}
    (hr0 : 1 ≤ r) (hr : r ≤ 4) (he0 : 1 ≤ e) (he : e ≤ 4) :
    let md := smallBlockDropWitness r e
    let mz := smallBlockZeroWitness r e
    let mg := smallBlockGrowthWitness r e
    Odd md ∧ Odd mz ∧ Odd mg ∧
      md % 2 ^ e = smallBlockResidue r e ∧
      mz % 2 ^ e = smallBlockResidue r e ∧
      mg % 2 ^ e = smallBlockResidue r e ∧
      blockPotentialChange r e md < 0 ∧
      blockPotentialChange r e mz = 0 ∧
      0 < blockPotentialChange r e mg := by
  interval_cases r <;> interval_cases e <;> decide

/-- Dropping positivity makes the displayed residue classification false. -/
theorem smallBlock_zero_counterexample :
    2 ^ 4 ∣ 3 ^ 1 * 0 - 1 ∧ 0 % 2 ^ 4 ≠ smallBlockResidue 1 4 := by
  decide

/-- At zero the signed potential formula itself fails, despite divisibility;
this preserves the truncated-subtraction counterexample for the new balance. -/
theorem blockPotentialChange_zero_counterexample :
    2 ^ 1 ∣ 3 ^ 1 * 0 - 1 ∧
      blockPotentialChange 1 1 0 ≠ blockPotentialDifferenceFormula 1 1 0 := by
  decide

/-- A concrete non-table residue fails the requested divisibility condition. -/
theorem smallBlock_wrong_residue_counterexample :
    ¬ 2 ^ 4 ∣ 3 ^ 1 * 3 - 1 ∧ 3 % 2 ^ 4 ≠ smallBlockResidue 1 4 := by
  decide

#print axioms CollatzBarrierDynamics.acceleratedOrbit_zero
#print axioms CollatzBarrierDynamics.acceleratedOrbit_succ
#print axioms CollatzBarrierDynamics.acceleratedOrbit_step_head
#print axioms CollatzBarrierDynamics.acceleratedOrbit_add
#print axioms CollatzBarrierDynamics.acceleratedOrbit_fixed_zero
#print axioms CollatzBarrierDynamics.acceleratedOrbit_odd_run
#print axioms CollatzBarrierDynamics.acceleratedOrbit_two_pow_mul
#print axioms CollatzBarrierDynamics.acceleratedOrbit_odd_then_even
#print axioms CollatzBarrierDynamics.scaled_block_difference
#print axioms CollatzBarrierDynamics.acceleratedOrbit_odd_then_even_scaled_difference
#print axioms CollatzBarrierDynamics.smallBlockTable_length
#print axioms CollatzBarrierDynamics.smallBlockTable_valid
#print axioms CollatzBarrierDynamics.smallBlockTable_complete
#print axioms CollatzBarrierDynamics.smallBlock_dvd_iff_residue
#print axioms CollatzBarrierDynamics.acceleratedOrbit_smallBlock
#print axioms CollatzBarrierDynamics.smallBlock_zero_counterexample
#print axioms CollatzBarrierDynamics.smallBlock_wrong_residue_counterexample

#print axioms CollatzBarrierDynamics.blockPotentialChange_eq

#print axioms CollatzBarrierDynamics.blockPotentialChange_sign

#print axioms CollatzBarrierDynamics.smallBlock_residue_all_potential_signs

#print axioms CollatzBarrierDynamics.blockPotentialChange_zero_counterexample
