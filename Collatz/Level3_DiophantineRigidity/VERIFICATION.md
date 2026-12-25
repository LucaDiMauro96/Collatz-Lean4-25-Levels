# Verifica ZFC — CollatzDiophantineRigidity

Comando eseguito dalla radice del progetto:

```bash
python3 Collatz/Level3_DiophantineRigidity/verify.py
```

Esito: **Lean 4.33.1, exit 0; 0 errori; 0 warning; 116/116
report di `#print axioms`; nessun `sorry`, `admit`, `native_decide`, `opaque` o
assioma custom.** Gli unici assiomi presenti sono `propext`,
`Classical.choice`, `Quot.sound` o un loro sottoinsieme. La tabella riproduce
l'output effettivo, completo dei namespace. Il log integrale è `checks/build.log`.

[P] = risultato incondizionato in ZFC. [C] = implicazione dimostrata le cui
premesse quantitative/dinamiche restano esplicite. Le definizioni
`BakerEffectiveGapHypothesis`, `NoDivergentOrbitHypothesis`,
`NontrivialCycleExclusionBound` e `BoxPointwiseTransferHypothesis` sono
interfacce [H], non teoremi asseriti.

## Tutti i teoremi e lemmi pubblici

| Dichiarazione | Stato | Output effettivo di `#print axioms` (senza il nome ripetuto) |
|---|---|---|
| `acceleratedOrbit_zero` | [P] | `does not depend on any axioms` |
| `acceleratedOrbit_succ` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `cycleCorrectionZ_zero` | [P] | `depends on axioms: [propext]` |
| `cycleCorrectionZ_succ_of_even` | [P] | `depends on axioms: [propext]` |
| `cycleCorrectionZ_succ_of_odd` | [P] | `depends on axioms: [propext]` |
| `cycleOdds_zero` | [P] | `does not depend on any axioms` |
| `cycleOdds_succ_of_even` | [P] | `depends on axioms: [propext]` |
| `cycleOdds_succ_of_odd` | [P] | `depends on axioms: [propext]` |
| `two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `cycleCorrection_zero` | [P] | `depends on axioms: [propext]` |
| `cycleCorrection_succ_of_even` | [P] | `depends on axioms: [propext]` |
| `cycleCorrection_succ_of_odd` | [P] | `depends on axioms: [propext]` |
| `natCast_cycleCorrection` | [P] | `depends on axioms: [propext]` |
| `cycleCorrectionZ_nonneg` | [P] | `depends on axioms: [propext]` |
| `cycleOdds_le` | [P] | `depends on axioms: [propext]` |
| `acceleratedStep_pos` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedOrbit_pos` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `cycleCorrectionZ_eq_zero_of_cycleOdds_eq_zero` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `cycleCorrection_eq_zero_of_cycleOdds_eq_zero` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `cycle_eq_addZ` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `cycle_eq_subZ` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycle_eq_add` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `cycle_eq_sub` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `cycle_eq_add_real` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycle_eq_sub_real` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `three_pow_le_two_pow_of_cycle` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycleCorrection_pos_iff_gap_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycle_exp_ratio` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycle_log_gap` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycleOdds_pos_of_cycle` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `zero_time_closed_and_cycleOdds_zero` | [P] | `does not depend on any axioms` |
| `zero_orbit_closed_and_cycleOdds_zero` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedStep_castZ_of_even` | [P] | `depends on axioms: [propext]` |
| `acceleratedStep_castZ_of_odd` | [P] | `depends on axioms: [propext]` |
| `two_mul_acceleratedStep_castZ_of_even` | [P] | `depends on axioms: [propext]` |
| `two_mul_acceleratedStep_castZ_of_odd` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `trivial_cycle_one_odd_step_at_zero` | [P] | `depends on axioms: [propext]` |
| `trivial_cycle_two_odd_step_at_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `trivial_cycle_from_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `trivial_cycle_from_two` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycleCorrection_pos_of_cycleOdds_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycleCorrection_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `exists_correction_eq_two_pow_of_cycleOdds_eq_one` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `single_odd_cycle_classify` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `single_odd_cycle_values` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `single_odd_cycle_eq_one_of_odd` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `diophantineLambda_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycle_le_correction_ratio` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycleCorrection_scaled_bound` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycleCorrection_bound` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cycle_le_sharp_correction_ratio` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `LogReduction.cycle_log_gap_int` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `LogReduction.cycle_log_gap` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `LogReduction.cycle_scaled_log_gap_int` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `LogReduction.two_div_three_lt_log_two` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `LogReduction.one_lt_log_three` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `LogReduction.four_div_three_lt_log_four` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `LogReduction.naive_log_lt_div_three_false` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `LogReduction.zero_period_cycle_counterexample` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.dyadicBlock_eq_image` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.card_dyadicBlock` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.one_le_of_mem_dyadicBlock` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.lower_le_of_mem_dyadicBlock` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.boxQuantDyadic_of_forall` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.boxQuantDyadic_of_boxPointwise` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.boxAsDyadic_of_boxPointwise` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.boxQuantDyadic_mono` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.boxAsDyadic_mono` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.boxAsDyadic_of_family` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.boxAsDyadic_exists_of_family` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.exists_mem_of_boxQuantDyadic` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.eventually_exists_mem_of_boxAsDyadic` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.boxPointwise_of_boxAsDyadic` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.boxQuantDyadic_good_add_bad` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.boxPointwise_of_boxAsDyadic_of_failureDensity` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.ne_two_of_mem_dyadicBlock` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.boxAsDyadic_ne_two` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.not_boxPointwise_ne_two` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `Modal.exists_boxAsDyadic_not_boxPointwise_of_noDivergentOrbit` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Modal.not_universal_boxPointwise_transfer` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.iterate_pos` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `Conditional.exists_lt_iterate_eq_of_boundedOrbit` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.boundedOrbit_meets_positive_period` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.reachesOne_of_boundedOrbit` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.boundedOrbit_of_period` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.boundedOrbit_of_reaches_bounded` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.acceleratedStep_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.acceleratedStep_one` | [P] | `depends on axioms: [propext]` |
| `Conditional.acceleratedStep_two` | [P] | `depends on axioms: [propext]` |
| `Conditional.positivePeriodicPoint_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.positivePeriodicPoint_two` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.accelerated_one_bounded` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.boundedOrbit_of_reachesOne` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.reachesOne_of_noDivergentOrbitHypothesis` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.noDivergent_iff_reachesOne` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.cycleEquation_one` | [P] | `depends on axioms: [propext]` |
| `Conditional.cycleEquation_two` | [P] | `depends on axioms: [propext]` |
| `Conditional.pow_two_lt_of_cycleEquation` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.cycleEquation_k_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.log_two_pow` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.log_three_pow` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.logGap_eq_log_div` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.logGap_pos_of_cycleEquation` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.logGap_lt_of_cycleEquation` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.baker_rigidity_of_cycleEquation` | [C] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.baker_upper_bound_of_cycleEquation` | [C] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.no_cycleEquation_of_baker_of_exclusion` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.onlyTrivialPositiveCycles_of_baker` | [C] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.reachesOne_of_noDivergent_and_baker` | [C] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.cycleEquation_scaled` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `Conditional.baker_incompatible_with_universal_nontrivial_exclusion` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `Conditional.cycleEquation_with_correction_two` | [P] | `depends on axioms: [propext]` |
| `boxAsDyadic_of_boxPointwise` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `boxPointwise_of_boxAsDyadic` | [C] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `no_nontrivial_cycle_of_diophantine_gap` | [C] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `collatz_global_convergence_of_rigidity` | [C] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
