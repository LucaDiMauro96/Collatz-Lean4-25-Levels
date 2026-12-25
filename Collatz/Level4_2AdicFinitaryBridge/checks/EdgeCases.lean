import Collatz.Level4_2AdicFinitaryBridge.Collatz2AdicFinitaryBridge

/-! Focused kernel checks for degenerate levels and the `S = 0,1` cases. -/

namespace Collatz2AdicFinitaryBridge.Level4EdgeTests

open Collatz2AdicFinitaryBridge
open Collatz2AdicFinitaryBridge.CollatzFinitaryBridge

set_option warningAsError true

/-- The length-two word of the trivial cycle based at `1`: odd, then even. -/
def wordOne : Fin 2 → Bool := fun i => decide (i.val = 0)

/-- The length-two word of the trivial cycle based at `2`: even, then odd. -/
def wordTwo : Fin 2 → Bool := fun i => decide (i.val = 1)

theorem wordOne_data :
    periodicOddCount 2 wordOne = 1 ∧ periodicCorrection 2 wordOne = 1 ∧
      periodicLambda 2 (periodicOddCount 2 wordOne) = 1 := by
  norm_num [periodicOddCount, periodicCorrection, periodicLambda, wordOne, Fin.init, Fin.last,
    CollatzFinitaryBridge.wordOdds, CollatzFinitaryBridge.wordCorrection,
    CollatzFinitaryBridge.periodicLambda]

theorem wordTwo_data :
    periodicOddCount 2 wordTwo = 1 ∧ periodicCorrection 2 wordTwo = 2 ∧
      periodicLambda 2 (periodicOddCount 2 wordTwo) = 1 := by
  norm_num [periodicOddCount, periodicCorrection, periodicLambda, wordTwo, Fin.init, Fin.last,
    CollatzFinitaryBridge.wordOdds, CollatzFinitaryBridge.wordCorrection,
    CollatzFinitaryBridge.periodicLambda]

theorem wordOne_actual_cycle :
    natAcceleratedOrbit 1 2 = 1 ∧ IsActualParityWord 2 wordOne (1 : ℤ) := by
  constructor
  · decide
  · intro i
    fin_cases i <;>
      norm_num [IsActualParityWord, MatchesParityBit, integerAcceleratedOrbit,
        integerAcceleratedStep, wordOne, Fin.init, Fin.last, Function.iterate_succ_apply]

theorem wordTwo_actual_cycle :
    natAcceleratedOrbit 2 2 = 2 ∧ IsActualParityWord 2 wordTwo (2 : ℤ) := by
  constructor
  · decide
  · intro i
    fin_cases i <;>
      norm_num [IsActualParityWord, MatchesParityBit, integerAcceleratedOrbit,
        integerAcceleratedStep, wordTwo, Fin.init, Fin.last, Function.iterate_succ_apply]

theorem wordOne_periodicState :
    periodicState (k := 2) (by omega) wordOne = natTo2Adic 1 := by
  apply (periodicState_eq_natTo2Adic_iff (by omega) wordOne 1).mpr
  intro L
  exact int_cast_wordResidue_of_affine_fixed (by omega)
    (by norm_num [affineRun, affineStep, wordOne, Fin.init, Fin.last]) L

theorem wordTwo_periodicState :
    periodicState (k := 2) (by omega) wordTwo = natTo2Adic 2 := by
  apply (periodicState_eq_natTo2Adic_iff (by omega) wordTwo 2).mpr
  intro L
  exact int_cast_wordResidue_of_affine_fixed (by omega)
    (by norm_num [affineRun, affineStep, wordTwo, Fin.init, Fin.last]) L

theorem odd_single_odd_witness_is_one :
    (1 : ℕ) % 2 = 1 ∧ (2 : ℕ) % 2 ≠ 1 := by decide

theorem all_even_three_data :
    periodicOddCount 3 (fun _ => false) = 0 ∧
      periodicCorrection 3 (fun _ => false) = 0 := by
  norm_num [periodicOddCount, periodicCorrection,
    CollatzFinitaryBridge.wordOdds, CollatzFinitaryBridge.wordCorrection,
    Fin.init, Fin.last]

theorem zmod_one_euler (w : ℕ → Bool) : eulerLagariasResidue 0 w = 0 :=
  CollatzTwoAdicFinitary.eulerLagariasResidue_zero w

theorem zmod_one_periodic {k : ℕ} (hk : 0 < k) (S : ℕ) (C : ℤ) :
    periodicResidue hk S C 0 = 0 :=
  CollatzFinitaryBridge.periodicResidue_at_zero hk S C

theorem one_bit_odd_negative_fixed :
    affineRun 1 (fun _ => true) (-1 : ℤ) = (-1 : ℤ) ∧
      ¬ ∃ z : ℤ, 0 < z ∧ affineRun 1 (fun _ => true) (z : ℚ) = (z : ℚ) := by
  constructor
  · norm_num [affineRun, affineStep]
  · rintro ⟨z, hzpos, hz⟩
    have hcycle := CollatzFinitaryBridge.cycle_equation_of_affine_fixed hz
    norm_num [CollatzFinitaryBridge.periodicLambda, CollatzFinitaryBridge.wordOdds,
      CollatzFinitaryBridge.wordCorrection] at hcycle
    omega

theorem binary_bits_differ_from_accelerated_parity_at_one :
    binaryBits (natTo2Adic 1) 2 = false ∧
      CollatzTwoAdicFinitary.parityVector 1 2 = true := by
  constructor
  · rw [binaryBits_natTo2Adic]
    decide
  · decide

/-- Excluding zero from the strong carry/cycle hypothesis is necessary:
the all-finitary version is false at the fixed point zero. -/
theorem all_finitary_cycle_exclusion_false :
    ¬ (∀ z : Coherent2AdicInt, IsFinitaryProgram z → ¬ NontrivialPeriodic z) := by
  intro h
  exact h (natTo2Adic 0)
    ((isFinitaryProgram_iff_exists_nat (natTo2Adic 0)).mpr ⟨0, rfl⟩)
    nontrivialPeriodic_zero

#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.all_finitary_cycle_exclusion_false
#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.wordOne_data
#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.wordTwo_data
#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.wordOne_actual_cycle
#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.wordTwo_actual_cycle
#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.wordOne_periodicState
#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.wordTwo_periodicState
#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.all_even_three_data
#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.zmod_one_euler
#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.zmod_one_periodic
#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.one_bit_odd_negative_fixed
#print axioms Collatz2AdicFinitaryBridge.Level4EdgeTests.binary_bits_differ_from_accelerated_parity_at_one

end Collatz2AdicFinitaryBridge.Level4EdgeTests
