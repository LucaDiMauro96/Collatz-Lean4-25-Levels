# Verification — Level 15 Multi-Step Barrier Dynamics

## Identità del sorgente

- File: `Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean`.
- Lunghezza: 69662 linee; 2851887 byte.
- SHA-256: `d5865436ab7d10e5a94e55dc3a2e61c9f42ed59ade117c30e86d6a923cf5aa7b`.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- `maxRecDepth 10000` è usato soltanto per riduzione ordinaria annidata, non per saltare controlli del kernel.

## Stato delle build

- Standalone integrato: PASS, 1217.07 secondi, 418/418 rapporti standard, zero errori/warning, picco 14.72 GB.
- Compilazione diretta `lake env lean`: PASS, 1178.90 secondi, 418/418 rapporti, zero errori/warning, picco 14.61 GB.
- `lake build Collatz`: PASS, 8722 job, 1260.28 secondi, zero errori/warning.
- `lake build`: PASS, 8734 job, 5.07 secondi, zero errori/warning.
- Audit installato `checks/release/Axioms.lean`: PASS, 418/418 rapporti, 9.01 secondi.

## Copertura e policy

- 418 dichiarazioni pubbliche e 418 rapporti `#print axioms` reali nel sorgente; 2 dichiarazioni private controllate dalla build.
- Attributi: `simp` e `reducible`; zero nomi con apostrofo.
- 256 chunk ordinari: 253–256 testimoni, 65.533 input, copertura completa e ordinata.
- Nessun `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, assioma custom o kernel-skip nel codice attivo.
- Audit indipendenti: Python e C++ su tutte le 65.533 righe; 15.360 controlli formula/segno e 48 testimoni per i 16 residui.
- Scope: `finite_c13` è finito; nessun drift globale o Collatz incondizionato.

## Tabella completa degli assiomi

Ogni riga deriva da un reale `#print axioms` sul modulo installato. «Nessuno» indica `does not depend on any axioms`; tutte le altre dipendenze sono sottoinsiemi di `propext`, `Classical.choice`, `Quot.sound`.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Attributi | Tipo | Riga | Assiomi |
|---:|---|---|---|---:|---|
| 1 | `Nat.popCount` | — | def | 19 | propext, Quot.sound |
| 2 | `CollatzBarrierDynamics.bitIslands` | — | def | 26 | propext, Quot.sound |
| 3 | `CollatzBarrierDynamics.barrierPotential` | — | def | 29 | propext, Quot.sound |
| 4 | `CollatzBarrierDynamics.acceleratedStep` | — | def | 33 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzBarrierDynamics.acceleratedOrbit` | — | def | 37 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzBarrierDynamics.RequestedEvenIslandInvariance` | — | def | 40 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzBarrierDynamics.RequestedEvenPotentialDropOne` | — | def | 44 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzBarrierDynamics.RequestedOddRunPlusTwo` | — | def | 49 | propext, Quot.sound |
| 9 | `CollatzBarrierDynamics.RequestedC12` | — | def | 54 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzBarrierDynamics.even_counterexample_at_two` | — | theorem | 60 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzBarrierDynamics.even_counterexample_at_six` | — | theorem | 66 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzBarrierDynamics.requestedEvenIslandInvariance_refuted` | — | theorem | 73 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzBarrierDynamics.requestedEvenPotentialDropOne_refuted` | — | theorem | 81 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzBarrierDynamics.requestedOddRunPlusTwo_refuted` | — | theorem | 90 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzBarrierDynamics.no_drop_31_through_61` | — | theorem | 97 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzBarrierDynamics.earliest_drop_31` | — | theorem | 103 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzBarrierDynamics.requestedC12_refuted` | — | theorem | 110 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzBarrierDynamics.literal_core_objective_refuted` | — | theorem | 119 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzBarrierDynamics.standardStep` | — | def | 130 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzBarrierDynamics.standardOrbit` | — | def | 134 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzBarrierDynamics.AcceleratedConverges` | — | def | 137 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzBarrierDynamics.StandardConverges` | — | def | 141 | propext, Classical.choice, Quot.sound |
| 23 | `CollatzBarrierDynamics.StandardReaches` | — | def | 145 | propext, Classical.choice, Quot.sound |
| 24 | `CollatzBarrierDynamics.AcceleratedCollatzConjecture` | — | def | 149 | propext, Classical.choice, Quot.sound |
| 25 | `CollatzBarrierDynamics.StandardCollatzConjecture` | — | def | 153 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzBarrierDynamics.BoundedBarrierPotentialDrop` | — | def | 158 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzBarrierDynamics.BarrierPotentialDriftHypothesis` | — | def | 166 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzBarrierDynamics.barrierPotentialDriftHypothesis_of_boundedBarrierPotentialDrop` | — | theorem | 171 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzBarrierDynamics.acceleratedOrbit_zero` | @[simp] | theorem | 176 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzBarrierDynamics.standardOrbit_zero` | @[simp] | theorem | 178 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzBarrierDynamics.acceleratedOrbit_succ` | — | theorem | 180 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzBarrierDynamics.acceleratedOrbit_add` | — | theorem | 184 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzBarrierDynamics.standardOrbit_add` | — | theorem | 189 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzBarrierDynamics.acceleratedStep_one` | @[simp] | theorem | 194 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzBarrierDynamics.acceleratedStep_two` | @[simp] | theorem | 197 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzBarrierDynamics.acceleratedStep_pos` | — | theorem | 201 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzBarrierDynamics.acceleratedOrbit_pos` | — | theorem | 211 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzBarrierDynamics.standardReaches_refl` | — | theorem | 219 | propext, Classical.choice, Quot.sound |
| 39 | `CollatzBarrierDynamics.standardReaches_trans` | — | theorem | 221 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzBarrierDynamics.standardReaches_acceleratedStep` | — | theorem | 230 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzBarrierDynamics.standardReaches_acceleratedOrbit` | — | theorem | 243 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzBarrierDynamics.standardConverges_of_acceleratedConverges` | — | theorem | 252 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzBarrierDynamics.acceleratedCollatzConjecture_of_boundedBarrierPotentialDrop` | — | theorem | 260 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzBarrierDynamics.acceleratedCollatzConjecture_of_barrierPotentialDrift` | — | theorem | 287 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzBarrierDynamics.standardCollatzConjecture_of_acceleratedCollatz` | — | theorem | 294 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzBarrierDynamics.standardCollatzConjecture_of_barrierPotentialDrift` | — | theorem | 300 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzBarrierDynamics.collatzConjectures_of_boundedBarrierPotentialDrop` | — | theorem | 307 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzBarrierDynamics.collatzConjectures_of_barrierPotentialDrift` | — | theorem | 316 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzBarrierDynamics.bitPotential` | — | def | 337 | propext, Quot.sound |
| 50 | `CollatzBarrierDynamics.BitPotentialDriftHypothesis` | — | def | 340 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzBarrierDynamics.barrier_drop_same_time_weighted_counterexample` | — | theorem | 348 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzBarrierDynamics.acceleratedCollatzConjecture_of_bitPotentialDrift` | — | theorem | 366 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzBarrierDynamics.standardCollatzConjecture_of_bitPotentialDrift` | — | theorem | 397 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzBarrierDynamics.collatzConjectures_of_bitPotentialDrift` | — | theorem | 403 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzBarrierDynamics.popCount_zero` | @[simp] | theorem | 418 | propext, Quot.sound |
| 56 | `CollatzBarrierDynamics.popCount_bit` | @[simp] | theorem | 420 | propext, Quot.sound |
| 57 | `CollatzBarrierDynamics.xor_shiftRight_one_bit` | — | theorem | 429 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzBarrierDynamics.bitIslands_zero` | @[simp] | theorem | 436 | propext, Quot.sound |
| 59 | `CollatzBarrierDynamics.bitIslands_bit` | — | theorem | 439 | propext, Classical.choice, Quot.sound |
| 60 | `CollatzBarrierDynamics.popCount_two_mul` | @[simp] | theorem | 444 | propext, Quot.sound |
| 61 | `CollatzBarrierDynamics.bitIslands_two_mul` | — | theorem | 449 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzBarrierDynamics.size_two_mul` | @[simp] | theorem | 453 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzBarrierDynamics.bitIslands_two_mul_half` | — | theorem | 459 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzBarrierDynamics.barrierPotential_two_mul` | — | theorem | 465 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzBarrierDynamics.barrierPotential_div_two` | — | theorem | 472 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzBarrierDynamics.bitIslands_div_two` | — | theorem | 478 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzBarrierDynamics.bitIslands_div_two_of_mod_four_eq_zero` | — | theorem | 484 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzBarrierDynamics.bitIslands_div_two_of_mod_four_eq_two` | — | theorem | 492 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzBarrierDynamics.barrierPotential_div_two_of_mod_four_eq_zero` | — | theorem | 500 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzBarrierDynamics.barrierPotential_div_two_of_mod_four_eq_two` | — | theorem | 510 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzBarrierDynamics.acceleratedStep_of_even` | — | theorem | 520 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzBarrierDynamics.not_even_step_bitIslands_invariant` | — | theorem | 524 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzBarrierDynamics.not_even_step_barrierPotential_drop_one` | — | theorem | 533 | propext, Classical.choice, Quot.sound |
| 74 | `CollatzBarrierDynamics.even_step_counterexample_six` | — | theorem | 542 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzBarrierDynamics.barrierPotential_mul_two_pow_succ` | — | theorem | 549 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzBarrierDynamics.barrierPotential_div_two_pow` | — | theorem | 572 | propext, Classical.choice, Quot.sound |
| 77 | `CollatzBarrierDynamics.barrierPotential_div_two_pow_uncorrected_iff` | — | theorem | 584 | propext, Classical.choice, Quot.sound |
| 78 | `CollatzBarrierDynamics.barrierPotential_div_two_pow_of_odd_quotient` | — | theorem | 598 | propext, Classical.choice, Quot.sound |
| 79 | `CollatzBarrierDynamics.size_mul_two_pow` | — | theorem | 605 | propext, Quot.sound |
| 80 | `CollatzBarrierDynamics.popCount_mul_two_pow` | — | theorem | 610 | propext, Quot.sound |
| 81 | `CollatzBarrierDynamics.bitIslands_mul_two_pow_succ` | — | theorem | 619 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzBarrierDynamics.not_barrierPotential_div_two_pow_popCount_only_correction` | — | theorem | 639 | propext, Quot.sound |
| 83 | `CollatzBarrierDynamics.not_barrierPotential_div_two_pow_uncorrected` | — | theorem | 652 | propext, Quot.sound |
| 84 | `CollatzBarrierDynamics.not_barrierPotential_div_two_pow_uncorrected_positive` | — | theorem | 663 | propext, Quot.sound |
| 85 | `CollatzBarrierDynamics.barrierPotential_zero` | @[simp] | theorem | 695 | propext, Quot.sound |
| 86 | `CollatzBarrierDynamics.popCount_two_mul_add_one` | @[simp] | theorem | 697 | propext, Quot.sound |
| 87 | `CollatzBarrierDynamics.bitIslands_two_mul_add_one` | — | theorem | 701 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzBarrierDynamics.size_two_mul_add_one` | @[simp] | theorem | 705 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzBarrierDynamics.two_pow_succ_mul_sub_one` | — | theorem | 712 | propext, Quot.sound |
| 90 | `CollatzBarrierDynamics.popCount_two_pow_mul_sub_one` | — | theorem | 721 | propext, Quot.sound |
| 91 | `CollatzBarrierDynamics.size_two_pow_mul_sub_one` | — | theorem | 731 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzBarrierDynamics.bitIslands_two_mul_add_one_of_even` | — | theorem | 740 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzBarrierDynamics.bitIslands_two_mul_add_one_of_odd` | — | theorem | 753 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzBarrierDynamics.bitIslands_two_pow_succ_mul_sub_one` | — | theorem | 768 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzBarrierDynamics.bitIslands_odd_run` | — | theorem | 788 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzBarrierDynamics.barrierPotential_odd_run` | — | theorem | 794 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzBarrierDynamics.bitIslands_two_pow_sub_one` | — | theorem | 805 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzBarrierDynamics.popCount_two_pow_sub_one` | @[simp] | theorem | 809 | propext, Quot.sound |
| 99 | `CollatzBarrierDynamics.size_two_pow_sub_one` | @[simp] | theorem | 813 | propext, Classical.choice, Quot.sound |
| 100 | `CollatzBarrierDynamics.barrierPotential_two_pow_sub_one` | — | theorem | 817 | propext, Classical.choice, Quot.sound |
| 101 | `CollatzBarrierDynamics.bitIslands_odd_run_ne_add_two` | — | theorem | 823 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzBarrierDynamics.requestedOddRunIslandLaw` | — | def | 829 | propext, Quot.sound |
| 103 | `CollatzBarrierDynamics.requestedOddRunIslandLaw_refuted` | — | theorem | 834 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzBarrierDynamics.confirmed_requested_add_two_failures` | — | theorem | 841 | propext, Quot.sound |
| 105 | `CollatzBarrierDynamics.unguarded_even_potential_formula_refuted` | — | theorem | 881 | propext, Classical.choice, Quot.sound |
| 106 | `CollatzBarrierDynamics.RequestedBlockPotentialDrop` | — | def | 889 | propext, Quot.sound |
| 107 | `CollatzBarrierDynamics.requestedBlockPotentialDrop_refuted` | — | theorem | 896 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzBarrierDynamics.minimal_block_orbit_and_potential_values` | — | theorem | 904 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzBarrierDynamics.block_potential_corrected` | — | theorem | 911 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzBarrierDynamics.acceleratedOrbit_step_head` | — | lemma | 940 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzBarrierDynamics.acceleratedOrbit_fixed_zero` | — | lemma | 946 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzBarrierDynamics.acceleratedOrbit_odd_run` | — | theorem | 977 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzBarrierDynamics.acceleratedOrbit_two_pow_mul` | — | theorem | 999 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzBarrierDynamics.acceleratedOrbit_odd_then_even` | — | theorem | 1008 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzBarrierDynamics.blockPotentialChange` | — | def | 1017 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzBarrierDynamics.blockPotentialDifferenceFormula` | — | def | 1022 | propext, Quot.sound |
| 117 | `CollatzBarrierDynamics.blockPotentialChange_eq` | — | theorem | 1029 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzBarrierDynamics.blockPotentialChange_sign` | — | theorem | 1056 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzBarrierDynamics.scaled_block_difference` | — | theorem | 1071 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzBarrierDynamics.acceleratedOrbit_odd_then_even_scaled_difference` | — | theorem | 1092 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzBarrierDynamics.smallBlockResidue` | — | def | 1104 | Nessuno |
| 122 | `CollatzBarrierDynamics.smallBlockTable` | — | def | 1124 | Nessuno |
| 123 | `CollatzBarrierDynamics.smallBlockTable_length` | — | lemma | 1130 | Nessuno |
| 124 | `CollatzBarrierDynamics.smallBlockTable_valid` | — | theorem | 1134 | propext |
| 125 | `CollatzBarrierDynamics.smallBlockTable_complete` | — | theorem | 1141 | propext, Quot.sound |
| 126 | `CollatzBarrierDynamics.smallBlock_dvd_iff_residue` | — | theorem | 1148 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzBarrierDynamics.acceleratedOrbit_smallBlock` | — | theorem | 1158 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzBarrierDynamics.smallBlockDropWitness` | — | def | 1166 | Nessuno |
| 129 | `CollatzBarrierDynamics.smallBlockZeroWitness` | — | def | 1186 | Nessuno |
| 130 | `CollatzBarrierDynamics.smallBlockGrowthWitness` | — | def | 1206 | Nessuno |
| 131 | `CollatzBarrierDynamics.smallBlock_residue_all_potential_signs` | — | theorem | 1228 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzBarrierDynamics.smallBlock_zero_counterexample` | — | theorem | 1243 | propext |
| 133 | `CollatzBarrierDynamics.blockPotentialChange_zero_counterexample` | — | theorem | 1249 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzBarrierDynamics.smallBlock_wrong_residue_counterexample` | — | theorem | 1255 | propext |
| 135 | `CollatzBarrierDynamics.hasDoubleZeroAt` | — | def | 1290 | propext |
| 136 | `CollatzBarrierDynamics.mod_four_eq_zero_iff` | — | theorem | 1294 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzBarrierDynamics.hasDoubleZeroAt_iff_testBit` | — | theorem | 1299 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzBarrierDynamics.hasDoubleZeroAt_div_two` | — | theorem | 1307 | propext |
| 139 | `CollatzBarrierDynamics.hasDoubleZeroAt_shift_of_even` | — | theorem | 1312 | propext |
| 140 | `CollatzBarrierDynamics.hasDoubleZeroAt_div_pow` | — | theorem | 1317 | propext |
| 141 | `CollatzBarrierDynamics.hasDoubleZeroAt_mul_two_pow` | — | theorem | 1322 | propext |
| 142 | `CollatzBarrierDynamics.hasDoubleZeroAt_mul_two_pow_of_barrier` | — | theorem | 1329 | propext |
| 143 | `CollatzBarrierDynamics.mod_eight_eq_zero_iff` | — | theorem | 1334 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzBarrierDynamics.barriers_zero_one_of_mod_eight` | — | theorem | 1340 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzBarrierDynamics.hasDoubleZeroAt_of_pow_succ_succ_dvd` | — | theorem | 1345 | propext |
| 146 | `CollatzBarrierDynamics.hasDoubleZeroAt_of_lt` | — | theorem | 1353 | propext |
| 147 | `CollatzBarrierDynamics.even_of_hasDoubleZeroAt_zero` | — | theorem | 1358 | propext, Quot.sound |
| 148 | `CollatzBarrierDynamics.even_alone_insufficient` | — | theorem | 1365 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzBarrierDynamics.shift_does_not_require_even` | — | theorem | 1369 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzBarrierDynamics.same_position_halving_persistence_refuted` | — | theorem | 1374 | propext |
| 151 | `CollatzBarrierDynamics.barrier_position_monotonicity_refuted` | — | theorem | 1381 | propext |
| 152 | `CollatzBarrierDynamics.divisibility_characterization_refuted` | — | theorem | 1388 | propext |
| 153 | `CollatzBarrierDynamics.DropWithin` | @[reducible] | def | 1417 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzBarrierDynamics.even_step_bitIslands_invariance_refuted` | — | theorem | 1422 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzBarrierDynamics.even_step_potential_drop_one_refuted` | — | theorem | 1432 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzBarrierDynamics.n31_no_drop_within_c12` | — | theorem | 1442 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzBarrierDynamics.n31_first_drop` | — | theorem | 1446 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzBarrierDynamics.finite_c12_refuted` | — | theorem | 1454 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzBarrierDynamics.global_c12_refuted` | — | theorem | 1460 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzBarrierDynamics.audit_chunk_000` | — | theorem | 1465 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzBarrierDynamics.audit_chunk_001` | — | theorem | 1726 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzBarrierDynamics.audit_chunk_002` | — | theorem | 1990 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzBarrierDynamics.audit_chunk_003` | — | theorem | 2254 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzBarrierDynamics.audit_chunk_004` | — | theorem | 2518 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzBarrierDynamics.audit_chunk_005` | — | theorem | 2782 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzBarrierDynamics.audit_chunk_006` | — | theorem | 3046 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzBarrierDynamics.audit_chunk_007` | — | theorem | 3310 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzBarrierDynamics.audit_chunk_008` | — | theorem | 3574 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzBarrierDynamics.audit_chunk_009` | — | theorem | 3838 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzBarrierDynamics.audit_chunk_010` | — | theorem | 4102 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzBarrierDynamics.audit_chunk_011` | — | theorem | 4366 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzBarrierDynamics.audit_chunk_012` | — | theorem | 4630 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzBarrierDynamics.audit_chunk_013` | — | theorem | 4894 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzBarrierDynamics.audit_chunk_014` | — | theorem | 5158 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzBarrierDynamics.audit_chunk_015` | — | theorem | 5422 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzBarrierDynamics.audit_chunk_016` | — | theorem | 5686 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzBarrierDynamics.audit_chunk_017` | — | theorem | 5950 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzBarrierDynamics.audit_chunk_018` | — | theorem | 6214 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzBarrierDynamics.audit_chunk_019` | — | theorem | 6478 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzBarrierDynamics.audit_chunk_020` | — | theorem | 6742 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzBarrierDynamics.audit_chunk_021` | — | theorem | 7006 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzBarrierDynamics.audit_chunk_022` | — | theorem | 7270 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzBarrierDynamics.audit_chunk_023` | — | theorem | 7534 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzBarrierDynamics.audit_chunk_024` | — | theorem | 7798 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzBarrierDynamics.audit_chunk_025` | — | theorem | 8062 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzBarrierDynamics.audit_chunk_026` | — | theorem | 8326 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzBarrierDynamics.audit_chunk_027` | — | theorem | 8590 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzBarrierDynamics.audit_chunk_028` | — | theorem | 8854 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzBarrierDynamics.audit_chunk_029` | — | theorem | 9118 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzBarrierDynamics.audit_chunk_030` | — | theorem | 9382 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzBarrierDynamics.audit_chunk_031` | — | theorem | 9646 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzBarrierDynamics.audit_chunk_032` | — | theorem | 9910 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzBarrierDynamics.audit_chunk_033` | — | theorem | 10174 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzBarrierDynamics.audit_chunk_034` | — | theorem | 10438 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzBarrierDynamics.audit_chunk_035` | — | theorem | 10702 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzBarrierDynamics.audit_chunk_036` | — | theorem | 10966 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzBarrierDynamics.audit_chunk_037` | — | theorem | 11230 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzBarrierDynamics.audit_chunk_038` | — | theorem | 11494 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzBarrierDynamics.audit_chunk_039` | — | theorem | 11758 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzBarrierDynamics.audit_chunk_040` | — | theorem | 12022 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzBarrierDynamics.audit_chunk_041` | — | theorem | 12286 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzBarrierDynamics.audit_chunk_042` | — | theorem | 12550 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzBarrierDynamics.audit_chunk_043` | — | theorem | 12814 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzBarrierDynamics.audit_chunk_044` | — | theorem | 13078 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzBarrierDynamics.audit_chunk_045` | — | theorem | 13342 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzBarrierDynamics.audit_chunk_046` | — | theorem | 13606 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzBarrierDynamics.audit_chunk_047` | — | theorem | 13870 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzBarrierDynamics.audit_chunk_048` | — | theorem | 14134 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzBarrierDynamics.audit_chunk_049` | — | theorem | 14398 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzBarrierDynamics.audit_chunk_050` | — | theorem | 14662 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzBarrierDynamics.audit_chunk_051` | — | theorem | 14926 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzBarrierDynamics.audit_chunk_052` | — | theorem | 15190 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzBarrierDynamics.audit_chunk_053` | — | theorem | 15454 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzBarrierDynamics.audit_chunk_054` | — | theorem | 15718 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzBarrierDynamics.audit_chunk_055` | — | theorem | 15982 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzBarrierDynamics.audit_chunk_056` | — | theorem | 16246 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzBarrierDynamics.audit_chunk_057` | — | theorem | 16510 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzBarrierDynamics.audit_chunk_058` | — | theorem | 16774 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzBarrierDynamics.audit_chunk_059` | — | theorem | 17038 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzBarrierDynamics.audit_chunk_060` | — | theorem | 17302 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzBarrierDynamics.audit_chunk_061` | — | theorem | 17566 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzBarrierDynamics.audit_chunk_062` | — | theorem | 17830 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzBarrierDynamics.audit_chunk_063` | — | theorem | 18094 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzBarrierDynamics.audit_chunk_064` | — | theorem | 18358 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzBarrierDynamics.audit_chunk_065` | — | theorem | 18622 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzBarrierDynamics.audit_chunk_066` | — | theorem | 18886 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzBarrierDynamics.audit_chunk_067` | — | theorem | 19150 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzBarrierDynamics.audit_chunk_068` | — | theorem | 19414 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzBarrierDynamics.audit_chunk_069` | — | theorem | 19678 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzBarrierDynamics.audit_chunk_070` | — | theorem | 19942 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzBarrierDynamics.audit_chunk_071` | — | theorem | 20206 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzBarrierDynamics.audit_chunk_072` | — | theorem | 20470 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzBarrierDynamics.audit_chunk_073` | — | theorem | 20734 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzBarrierDynamics.audit_chunk_074` | — | theorem | 20998 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzBarrierDynamics.audit_chunk_075` | — | theorem | 21262 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzBarrierDynamics.audit_chunk_076` | — | theorem | 21526 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzBarrierDynamics.audit_chunk_077` | — | theorem | 21790 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzBarrierDynamics.audit_chunk_078` | — | theorem | 22054 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzBarrierDynamics.audit_chunk_079` | — | theorem | 22318 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzBarrierDynamics.audit_chunk_080` | — | theorem | 22582 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzBarrierDynamics.audit_chunk_081` | — | theorem | 22846 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzBarrierDynamics.audit_chunk_082` | — | theorem | 23110 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzBarrierDynamics.audit_chunk_083` | — | theorem | 23374 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzBarrierDynamics.audit_chunk_084` | — | theorem | 23638 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzBarrierDynamics.audit_chunk_085` | — | theorem | 23902 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzBarrierDynamics.audit_chunk_086` | — | theorem | 24166 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzBarrierDynamics.audit_chunk_087` | — | theorem | 24430 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzBarrierDynamics.audit_chunk_088` | — | theorem | 24694 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzBarrierDynamics.audit_chunk_089` | — | theorem | 24958 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzBarrierDynamics.audit_chunk_090` | — | theorem | 25222 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzBarrierDynamics.audit_chunk_091` | — | theorem | 25486 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzBarrierDynamics.audit_chunk_092` | — | theorem | 25750 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzBarrierDynamics.audit_chunk_093` | — | theorem | 26014 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzBarrierDynamics.audit_chunk_094` | — | theorem | 26278 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzBarrierDynamics.audit_chunk_095` | — | theorem | 26542 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzBarrierDynamics.audit_chunk_096` | — | theorem | 26806 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzBarrierDynamics.audit_chunk_097` | — | theorem | 27070 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzBarrierDynamics.audit_chunk_098` | — | theorem | 27334 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzBarrierDynamics.audit_chunk_099` | — | theorem | 27598 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzBarrierDynamics.audit_chunk_100` | — | theorem | 27862 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzBarrierDynamics.audit_chunk_101` | — | theorem | 28126 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzBarrierDynamics.audit_chunk_102` | — | theorem | 28390 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzBarrierDynamics.audit_chunk_103` | — | theorem | 28654 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzBarrierDynamics.audit_chunk_104` | — | theorem | 28918 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzBarrierDynamics.audit_chunk_105` | — | theorem | 29182 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzBarrierDynamics.audit_chunk_106` | — | theorem | 29446 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzBarrierDynamics.audit_chunk_107` | — | theorem | 29710 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzBarrierDynamics.audit_chunk_108` | — | theorem | 29974 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzBarrierDynamics.audit_chunk_109` | — | theorem | 30238 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzBarrierDynamics.audit_chunk_110` | — | theorem | 30502 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzBarrierDynamics.audit_chunk_111` | — | theorem | 30766 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzBarrierDynamics.audit_chunk_112` | — | theorem | 31030 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzBarrierDynamics.audit_chunk_113` | — | theorem | 31294 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzBarrierDynamics.audit_chunk_114` | — | theorem | 31558 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzBarrierDynamics.audit_chunk_115` | — | theorem | 31822 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzBarrierDynamics.audit_chunk_116` | — | theorem | 32086 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzBarrierDynamics.audit_chunk_117` | — | theorem | 32350 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzBarrierDynamics.audit_chunk_118` | — | theorem | 32614 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzBarrierDynamics.audit_chunk_119` | — | theorem | 32878 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzBarrierDynamics.audit_chunk_120` | — | theorem | 33142 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzBarrierDynamics.audit_chunk_121` | — | theorem | 33406 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzBarrierDynamics.audit_chunk_122` | — | theorem | 33670 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzBarrierDynamics.audit_chunk_123` | — | theorem | 33934 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzBarrierDynamics.audit_chunk_124` | — | theorem | 34198 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzBarrierDynamics.audit_chunk_125` | — | theorem | 34462 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzBarrierDynamics.audit_chunk_126` | — | theorem | 34726 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzBarrierDynamics.audit_chunk_127` | — | theorem | 34990 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzBarrierDynamics.audit_chunk_128` | — | theorem | 35254 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzBarrierDynamics.audit_chunk_129` | — | theorem | 35518 | propext, Classical.choice, Quot.sound |
| 290 | `CollatzBarrierDynamics.audit_chunk_130` | — | theorem | 35782 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzBarrierDynamics.audit_chunk_131` | — | theorem | 36046 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzBarrierDynamics.audit_chunk_132` | — | theorem | 36310 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzBarrierDynamics.audit_chunk_133` | — | theorem | 36574 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzBarrierDynamics.audit_chunk_134` | — | theorem | 36838 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzBarrierDynamics.audit_chunk_135` | — | theorem | 37102 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzBarrierDynamics.audit_chunk_136` | — | theorem | 37366 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzBarrierDynamics.audit_chunk_137` | — | theorem | 37630 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzBarrierDynamics.audit_chunk_138` | — | theorem | 37894 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzBarrierDynamics.audit_chunk_139` | — | theorem | 38158 | propext, Classical.choice, Quot.sound |
| 300 | `CollatzBarrierDynamics.audit_chunk_140` | — | theorem | 38422 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzBarrierDynamics.audit_chunk_141` | — | theorem | 38686 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzBarrierDynamics.audit_chunk_142` | — | theorem | 38950 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzBarrierDynamics.audit_chunk_143` | — | theorem | 39214 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzBarrierDynamics.audit_chunk_144` | — | theorem | 39478 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzBarrierDynamics.audit_chunk_145` | — | theorem | 39742 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzBarrierDynamics.audit_chunk_146` | — | theorem | 40006 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzBarrierDynamics.audit_chunk_147` | — | theorem | 40270 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzBarrierDynamics.audit_chunk_148` | — | theorem | 40534 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzBarrierDynamics.audit_chunk_149` | — | theorem | 40798 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzBarrierDynamics.audit_chunk_150` | — | theorem | 41062 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzBarrierDynamics.audit_chunk_151` | — | theorem | 41326 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzBarrierDynamics.audit_chunk_152` | — | theorem | 41590 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzBarrierDynamics.audit_chunk_153` | — | theorem | 41854 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzBarrierDynamics.audit_chunk_154` | — | theorem | 42118 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzBarrierDynamics.audit_chunk_155` | — | theorem | 42382 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzBarrierDynamics.audit_chunk_156` | — | theorem | 42646 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzBarrierDynamics.audit_chunk_157` | — | theorem | 42910 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzBarrierDynamics.audit_chunk_158` | — | theorem | 43174 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzBarrierDynamics.audit_chunk_159` | — | theorem | 43438 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzBarrierDynamics.audit_chunk_160` | — | theorem | 43702 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzBarrierDynamics.audit_chunk_161` | — | theorem | 43966 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzBarrierDynamics.audit_chunk_162` | — | theorem | 44230 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzBarrierDynamics.audit_chunk_163` | — | theorem | 44494 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzBarrierDynamics.audit_chunk_164` | — | theorem | 44758 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzBarrierDynamics.audit_chunk_165` | — | theorem | 45022 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzBarrierDynamics.audit_chunk_166` | — | theorem | 45286 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzBarrierDynamics.audit_chunk_167` | — | theorem | 45550 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzBarrierDynamics.audit_chunk_168` | — | theorem | 45814 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzBarrierDynamics.audit_chunk_169` | — | theorem | 46078 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzBarrierDynamics.audit_chunk_170` | — | theorem | 46342 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzBarrierDynamics.audit_chunk_171` | — | theorem | 46606 | propext, Classical.choice, Quot.sound |
| 332 | `CollatzBarrierDynamics.audit_chunk_172` | — | theorem | 46870 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzBarrierDynamics.audit_chunk_173` | — | theorem | 47134 | propext, Classical.choice, Quot.sound |
| 334 | `CollatzBarrierDynamics.audit_chunk_174` | — | theorem | 47398 | propext, Classical.choice, Quot.sound |
| 335 | `CollatzBarrierDynamics.audit_chunk_175` | — | theorem | 47662 | propext, Classical.choice, Quot.sound |
| 336 | `CollatzBarrierDynamics.audit_chunk_176` | — | theorem | 47926 | propext, Classical.choice, Quot.sound |
| 337 | `CollatzBarrierDynamics.audit_chunk_177` | — | theorem | 48190 | propext, Classical.choice, Quot.sound |
| 338 | `CollatzBarrierDynamics.audit_chunk_178` | — | theorem | 48454 | propext, Classical.choice, Quot.sound |
| 339 | `CollatzBarrierDynamics.audit_chunk_179` | — | theorem | 48718 | propext, Classical.choice, Quot.sound |
| 340 | `CollatzBarrierDynamics.audit_chunk_180` | — | theorem | 48982 | propext, Classical.choice, Quot.sound |
| 341 | `CollatzBarrierDynamics.audit_chunk_181` | — | theorem | 49246 | propext, Classical.choice, Quot.sound |
| 342 | `CollatzBarrierDynamics.audit_chunk_182` | — | theorem | 49510 | propext, Classical.choice, Quot.sound |
| 343 | `CollatzBarrierDynamics.audit_chunk_183` | — | theorem | 49774 | propext, Classical.choice, Quot.sound |
| 344 | `CollatzBarrierDynamics.audit_chunk_184` | — | theorem | 50038 | propext, Classical.choice, Quot.sound |
| 345 | `CollatzBarrierDynamics.audit_chunk_185` | — | theorem | 50302 | propext, Classical.choice, Quot.sound |
| 346 | `CollatzBarrierDynamics.audit_chunk_186` | — | theorem | 50566 | propext, Classical.choice, Quot.sound |
| 347 | `CollatzBarrierDynamics.audit_chunk_187` | — | theorem | 50830 | propext, Classical.choice, Quot.sound |
| 348 | `CollatzBarrierDynamics.audit_chunk_188` | — | theorem | 51094 | propext, Classical.choice, Quot.sound |
| 349 | `CollatzBarrierDynamics.audit_chunk_189` | — | theorem | 51358 | propext, Classical.choice, Quot.sound |
| 350 | `CollatzBarrierDynamics.audit_chunk_190` | — | theorem | 51622 | propext, Classical.choice, Quot.sound |
| 351 | `CollatzBarrierDynamics.audit_chunk_191` | — | theorem | 51886 | propext, Classical.choice, Quot.sound |
| 352 | `CollatzBarrierDynamics.audit_chunk_192` | — | theorem | 52150 | propext, Classical.choice, Quot.sound |
| 353 | `CollatzBarrierDynamics.audit_chunk_193` | — | theorem | 52414 | propext, Classical.choice, Quot.sound |
| 354 | `CollatzBarrierDynamics.audit_chunk_194` | — | theorem | 52678 | propext, Classical.choice, Quot.sound |
| 355 | `CollatzBarrierDynamics.audit_chunk_195` | — | theorem | 52942 | propext, Classical.choice, Quot.sound |
| 356 | `CollatzBarrierDynamics.audit_chunk_196` | — | theorem | 53206 | propext, Classical.choice, Quot.sound |
| 357 | `CollatzBarrierDynamics.audit_chunk_197` | — | theorem | 53470 | propext, Classical.choice, Quot.sound |
| 358 | `CollatzBarrierDynamics.audit_chunk_198` | — | theorem | 53734 | propext, Classical.choice, Quot.sound |
| 359 | `CollatzBarrierDynamics.audit_chunk_199` | — | theorem | 53998 | propext, Classical.choice, Quot.sound |
| 360 | `CollatzBarrierDynamics.audit_chunk_200` | — | theorem | 54262 | propext, Classical.choice, Quot.sound |
| 361 | `CollatzBarrierDynamics.audit_chunk_201` | — | theorem | 54526 | propext, Classical.choice, Quot.sound |
| 362 | `CollatzBarrierDynamics.audit_chunk_202` | — | theorem | 54790 | propext, Classical.choice, Quot.sound |
| 363 | `CollatzBarrierDynamics.audit_chunk_203` | — | theorem | 55054 | propext, Classical.choice, Quot.sound |
| 364 | `CollatzBarrierDynamics.audit_chunk_204` | — | theorem | 55318 | propext, Classical.choice, Quot.sound |
| 365 | `CollatzBarrierDynamics.audit_chunk_205` | — | theorem | 55582 | propext, Classical.choice, Quot.sound |
| 366 | `CollatzBarrierDynamics.audit_chunk_206` | — | theorem | 55846 | propext, Classical.choice, Quot.sound |
| 367 | `CollatzBarrierDynamics.audit_chunk_207` | — | theorem | 56110 | propext, Classical.choice, Quot.sound |
| 368 | `CollatzBarrierDynamics.audit_chunk_208` | — | theorem | 56374 | propext, Classical.choice, Quot.sound |
| 369 | `CollatzBarrierDynamics.audit_chunk_209` | — | theorem | 56638 | propext, Classical.choice, Quot.sound |
| 370 | `CollatzBarrierDynamics.audit_chunk_210` | — | theorem | 56902 | propext, Classical.choice, Quot.sound |
| 371 | `CollatzBarrierDynamics.audit_chunk_211` | — | theorem | 57166 | propext, Classical.choice, Quot.sound |
| 372 | `CollatzBarrierDynamics.audit_chunk_212` | — | theorem | 57430 | propext, Classical.choice, Quot.sound |
| 373 | `CollatzBarrierDynamics.audit_chunk_213` | — | theorem | 57694 | propext, Classical.choice, Quot.sound |
| 374 | `CollatzBarrierDynamics.audit_chunk_214` | — | theorem | 57958 | propext, Classical.choice, Quot.sound |
| 375 | `CollatzBarrierDynamics.audit_chunk_215` | — | theorem | 58222 | propext, Classical.choice, Quot.sound |
| 376 | `CollatzBarrierDynamics.audit_chunk_216` | — | theorem | 58486 | propext, Classical.choice, Quot.sound |
| 377 | `CollatzBarrierDynamics.audit_chunk_217` | — | theorem | 58750 | propext, Classical.choice, Quot.sound |
| 378 | `CollatzBarrierDynamics.audit_chunk_218` | — | theorem | 59014 | propext, Classical.choice, Quot.sound |
| 379 | `CollatzBarrierDynamics.audit_chunk_219` | — | theorem | 59278 | propext, Classical.choice, Quot.sound |
| 380 | `CollatzBarrierDynamics.audit_chunk_220` | — | theorem | 59542 | propext, Classical.choice, Quot.sound |
| 381 | `CollatzBarrierDynamics.audit_chunk_221` | — | theorem | 59806 | propext, Classical.choice, Quot.sound |
| 382 | `CollatzBarrierDynamics.audit_chunk_222` | — | theorem | 60070 | propext, Classical.choice, Quot.sound |
| 383 | `CollatzBarrierDynamics.audit_chunk_223` | — | theorem | 60334 | propext, Classical.choice, Quot.sound |
| 384 | `CollatzBarrierDynamics.audit_chunk_224` | — | theorem | 60598 | propext, Classical.choice, Quot.sound |
| 385 | `CollatzBarrierDynamics.audit_chunk_225` | — | theorem | 60862 | propext, Classical.choice, Quot.sound |
| 386 | `CollatzBarrierDynamics.audit_chunk_226` | — | theorem | 61126 | propext, Classical.choice, Quot.sound |
| 387 | `CollatzBarrierDynamics.audit_chunk_227` | — | theorem | 61390 | propext, Classical.choice, Quot.sound |
| 388 | `CollatzBarrierDynamics.audit_chunk_228` | — | theorem | 61654 | propext, Classical.choice, Quot.sound |
| 389 | `CollatzBarrierDynamics.audit_chunk_229` | — | theorem | 61918 | propext, Classical.choice, Quot.sound |
| 390 | `CollatzBarrierDynamics.audit_chunk_230` | — | theorem | 62182 | propext, Classical.choice, Quot.sound |
| 391 | `CollatzBarrierDynamics.audit_chunk_231` | — | theorem | 62446 | propext, Classical.choice, Quot.sound |
| 392 | `CollatzBarrierDynamics.audit_chunk_232` | — | theorem | 62710 | propext, Classical.choice, Quot.sound |
| 393 | `CollatzBarrierDynamics.audit_chunk_233` | — | theorem | 62974 | propext, Classical.choice, Quot.sound |
| 394 | `CollatzBarrierDynamics.audit_chunk_234` | — | theorem | 63238 | propext, Classical.choice, Quot.sound |
| 395 | `CollatzBarrierDynamics.audit_chunk_235` | — | theorem | 63502 | propext, Classical.choice, Quot.sound |
| 396 | `CollatzBarrierDynamics.audit_chunk_236` | — | theorem | 63766 | propext, Classical.choice, Quot.sound |
| 397 | `CollatzBarrierDynamics.audit_chunk_237` | — | theorem | 64030 | propext, Classical.choice, Quot.sound |
| 398 | `CollatzBarrierDynamics.audit_chunk_238` | — | theorem | 64294 | propext, Classical.choice, Quot.sound |
| 399 | `CollatzBarrierDynamics.audit_chunk_239` | — | theorem | 64558 | propext, Classical.choice, Quot.sound |
| 400 | `CollatzBarrierDynamics.audit_chunk_240` | — | theorem | 64822 | propext, Classical.choice, Quot.sound |
| 401 | `CollatzBarrierDynamics.audit_chunk_241` | — | theorem | 65086 | propext, Classical.choice, Quot.sound |
| 402 | `CollatzBarrierDynamics.audit_chunk_242` | — | theorem | 65350 | propext, Classical.choice, Quot.sound |
| 403 | `CollatzBarrierDynamics.audit_chunk_243` | — | theorem | 65614 | propext, Classical.choice, Quot.sound |
| 404 | `CollatzBarrierDynamics.audit_chunk_244` | — | theorem | 65878 | propext, Classical.choice, Quot.sound |
| 405 | `CollatzBarrierDynamics.audit_chunk_245` | — | theorem | 66142 | propext, Classical.choice, Quot.sound |
| 406 | `CollatzBarrierDynamics.audit_chunk_246` | — | theorem | 66406 | propext, Classical.choice, Quot.sound |
| 407 | `CollatzBarrierDynamics.audit_chunk_247` | — | theorem | 66670 | propext, Classical.choice, Quot.sound |
| 408 | `CollatzBarrierDynamics.audit_chunk_248` | — | theorem | 66934 | propext, Classical.choice, Quot.sound |
| 409 | `CollatzBarrierDynamics.audit_chunk_249` | — | theorem | 67198 | propext, Classical.choice, Quot.sound |
| 410 | `CollatzBarrierDynamics.audit_chunk_250` | — | theorem | 67462 | propext, Classical.choice, Quot.sound |
| 411 | `CollatzBarrierDynamics.audit_chunk_251` | — | theorem | 67726 | propext, Classical.choice, Quot.sound |
| 412 | `CollatzBarrierDynamics.audit_chunk_252` | — | theorem | 67990 | propext, Classical.choice, Quot.sound |
| 413 | `CollatzBarrierDynamics.audit_chunk_253` | — | theorem | 68254 | propext, Classical.choice, Quot.sound |
| 414 | `CollatzBarrierDynamics.audit_chunk_254` | — | theorem | 68518 | propext, Classical.choice, Quot.sound |
| 415 | `CollatzBarrierDynamics.audit_chunk_255` | — | theorem | 68782 | propext, Classical.choice, Quot.sound |
| 416 | `CollatzBarrierDynamics.finite_c13` | — | theorem | 69047 | propext, Classical.choice, Quot.sound |
| 417 | `CollatzBarrierDynamics.finite_c13_sharp` | — | theorem | 69313 | propext, Classical.choice, Quot.sound |
| 418 | `CollatzBarrierDynamics.finite_c13_isLeast` | — | theorem | 69326 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
