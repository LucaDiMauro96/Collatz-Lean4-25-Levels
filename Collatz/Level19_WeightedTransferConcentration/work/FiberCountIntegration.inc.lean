/-
Paste after m5's `A_integration.inc.lean`, m4's `RebelCountDecay.lean` core,
and the non-duplicate declarations from `TailIntegration.inc.lean`.

This adapter proves the exact A API consumed by `card_rebels_eq_binomialTail`.
It introduces no axioms or hypotheses about Collatz.
-/

open scoped BigOperators

theorem cycleOdds_le_time (n k : ℕ) : cycleOdds n k ≤ k := by
  induction k generalizing n with
  | zero => simp [cycleOdds]
  | succ k ih =>
      rw [cycleOdds_succ_apply]
      have htail := ih (acceleratedStep n)
      split_ifs <;> omega

/-- Individual parity-count fibers, not merely their weighted generating function. -/
theorem cycleOdds_fiber_card (K j : ℕ) :
    (Finset.univ.filter fun n : Fin (2 ^ K) => cycleOdds n.val K = j).card =
      K.choose j := by
  induction K generalizing j with
  | zero => cases j <;> simp [cycleOdds]
  | succ K ih =>
      let pair := parityPreimagePair (evenPreimage K) (oddPreimage K)
      have hpair : Function.Bijective pair := by
        apply parityPreimagePair_bijective (stepResidue K)
          (evenPreimage K) (oddPreimage K)
        · exact stepResidue_evenPreimage K
        · exact stepResidue_oddPreimage K
        · exact evenPreimage_ne_oddPreimage K
        · intro x
          exact preimage_eq_even_or_odd x rfl
      have hsum (j : ℕ) :
          (Finset.univ.filter fun n : Fin (2 ^ (K + 1)) =>
            cycleOdds n.val (K + 1) = j).card =
          (Finset.univ.filter fun n : Fin (2 ^ K) => cycleOdds n.val K = j).card +
          (Finset.univ.filter fun n : Fin (2 ^ K) =>
            cycleOdds n.val K + 1 = j).card := by
        calc
          (Finset.univ.filter fun n : Fin (2 ^ (K + 1)) =>
              cycleOdds n.val (K + 1) = j).card =
              ∑ n : Fin (2 ^ (K + 1)),
                if cycleOdds n.val (K + 1) = j then 1 else 0 := by
            symm
            simpa using Finset.sum_boole
              (fun n : Fin (2 ^ (K + 1)) => cycleOdds n.val (K + 1) = j) Finset.univ
          _ = ∑ p : Fin (2 ^ K) × Bool,
                if cycleOdds (pair p).val (K + 1) = j then 1 else 0 := by
            symm
            exact Fintype.sum_bijective pair hpair _ _ (fun _ => rfl)
          _ = (∑ r : Fin (2 ^ K), if cycleOdds r.val K + 1 = j then 1 else 0) +
                (∑ r : Fin (2 ^ K), if cycleOdds r.val K = j then 1 else 0) := by
            rw [Fintype.sum_prod_type]
            simp [pair, parityPreimagePair, Fintype.sum_bool, Finset.sum_add_distrib]
          _ = (∑ r : Fin (2 ^ K), if cycleOdds r.val K = j then 1 else 0) +
                (∑ r : Fin (2 ^ K), if cycleOdds r.val K + 1 = j then 1 else 0) :=
            Nat.add_comm _ _
          _ = (Finset.univ.filter fun n : Fin (2 ^ K) => cycleOdds n.val K = j).card +
                (Finset.univ.filter fun n : Fin (2 ^ K) =>
                  cycleOdds n.val K + 1 = j).card := by
            rw [Finset.sum_boole, Finset.sum_boole]
      cases j with
      | zero =>
          rw [hsum]
          have hzero : (Finset.univ.filter fun n : Fin (2 ^ K) =>
              cycleOdds n.val K + 1 = 0) = ∅ := by
            apply Finset.filter_false_of_mem
            intro n _hn
            simp
          rw [hzero, ih 0]
          simp
      | succ j =>
          rw [hsum]
          have hplus : (Finset.univ.filter fun n : Fin (2 ^ K) =>
              cycleOdds n.val K + 1 = j + 1) =
              (Finset.univ.filter fun n : Fin (2 ^ K) => cycleOdds n.val K = j) := by
            apply Finset.filter_congr
            intro n _hn
            simp
          rw [hplus, ih (j + 1), ih j, Nat.choose_succ_succ]
          exact Nat.add_comm _ _

/-- Closed-form exact rebel count, with both premises discharged by the adapter above. -/
theorem rebelCount_eq_binomialTail (k : ℕ) :
    rebelCount cycleOdds k = binomialTail k (minOddsForGrowth k) := by
  unfold rebelCount rebelResidues
  apply card_rebels_eq_binomialTail (fun n : Fin (2 ^ k) => cycleOdds n.val k) k
  · intro n
    exact cycleOdds_le_time n.val k
  · exact cycleOdds_fiber_card k

@[simp] theorem rebelCount_certificate_zero : rebelCount cycleOdds 0 = 1 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_zero]
  decide

@[simp] theorem rebelCount_certificate_one : rebelCount cycleOdds 1 = 1 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_one]
  decide

@[simp] theorem rebelCount_certificate_two : rebelCount cycleOdds 2 = 1 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_two]
  decide

@[simp] theorem rebelCount_certificate_three : rebelCount cycleOdds 3 = 4 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_three]
  decide

@[simp] theorem rebelCount_certificate_four : rebelCount cycleOdds 4 = 5 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_four]
  decide

@[simp] theorem rebelCount_certificate_five : rebelCount cycleOdds 5 = 6 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_five]
  decide

@[simp] theorem rebelCount_certificate_six : rebelCount cycleOdds 6 = 22 := by
  rw [rebelCount_eq_binomialTail, minOddsForGrowth_six]
  decide

/-- Fully discharged exponential decay for the actual Collatz rebel density at `λ = 2`. -/
theorem tendsto_rebelCountDensity_two :
    Tendsto (fun k => (rebelCount cycleOdds k : ℚ) / 2 ^ k) atTop (𝓝 0) := by
  refine tendsto_rebelDensity_two (rebelCount cycleOdds) minOddsForGrowth ?_ ?_
  · intro k hk
    exact minOddsForGrowth_linear_lower hk
  · intro k
    have hbase : (1 + (2 : ℚ)) = 3 := by norm_num
    simpa only [hbase] using rebelCount_chernoff cycleOdds
      (fun j x => sum_cycleOdds_pow x j) k 2 (by norm_num)

/-- Fully discharged exponential decay for the actual Collatz rebel density at `λ = 3/2`. -/
theorem tendsto_rebelCountDensity_three_halves :
    Tendsto (fun k => (rebelCount cycleOdds k : ℚ) / 2 ^ k) atTop (𝓝 0) := by
  refine tendsto_rebelDensity_three_halves (rebelCount cycleOdds) minOddsForGrowth ?_ ?_
  · intro k hk
    exact minOddsForGrowth_linear_lower hk
  · intro k
    have hbase : (1 + (3 / 2 : ℚ)) = 5 / 2 := by norm_num
    simpa only [hbase] using rebelCount_chernoff cycleOdds
      (fun j x => sum_cycleOdds_pow x j) k (3 / 2) (by norm_num)
