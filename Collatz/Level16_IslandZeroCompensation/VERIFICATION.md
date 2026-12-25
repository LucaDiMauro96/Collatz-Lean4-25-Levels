# Verification — Level 16 Island/Zero Compensation

## Identità del sorgente

- File: `Collatz/Level16_IslandZeroCompensation/CollatzIslandCompensation.lean`.
- Lunghezza: 69971 linee; 2853917 byte.
- SHA-256: `fb42f1eb177393325ef2a1396fb86f498005b385c05cdfd586b0f95b62a7ebef`.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- `maxRecDepth 10000` e `maxHeartbeats 1000000` regolano la riduzione/elaborazione ordinaria; nessun controllo kernel viene saltato.

## Stato delle build

- Standalone integrato dello swarm: PASS, 1463,63 secondi, 423/423 rapporti standard, zero errori/warning, picco 14.172.684 KiB.
- Compilazione diretta installata: PASS, 1403,36 secondi, 423/423 rapporti standard, zero errori/warning, picco 14.478.964 KiB.
- `lake build Collatz`: PASS, 8723 job, 1419,23 secondi, zero errori/warning, picco 14.148.728 KiB.
- `lake build`: PASS, 8735 job, 5,05 secondi, zero errori/warning.
- Audit installato `checks/release/Axioms.lean`: PASS, 423/423 rapporti, 6,92 secondi.
- `checks/KeyStatements.lean`: PASS, 23/23 controlli, 2,77 secondi.

## Copertura e policy

- 423 dichiarazioni pubbliche, 423 rapporti `#print axioms`; zero private e zero nomi con apostrofo.
- 14 dichiarazioni con attributi (`simp` e `reducible`).
- 256 chunk ordinari: 253–256 testimoni, 65.533 input, 256 rami di dispatch.
- Nessun `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, `partial`, assioma custom o kernel-skip nel codice attivo.
- Audit indipendenti: 65.533 primi tempi e precedenti non-drop; un milione di controlli strutturali; due implementazioni per primitive, 16 blocchi e 80 transizioni.
- Manifest precedenti: 12/12 verificati nei Livelli 4–15; nessun manifest presente nei Livelli 1–3; hash sigillati Level 14–15 confermati.
- Scope: il risultato $c_{\mathrm{reg}}=13$ è finito; nessun drift globale o Collatz incondizionato.

## Tabella completa degli assiomi

Ogni riga deriva da un reale `#print axioms` sul modulo installato. «Nessuno» indica `does not depend on any axioms`; tutte le altre dipendenze sono sottoinsiemi di `propext`, `Classical.choice`, `Quot.sound`.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Attributi | Tipo | Riga | Assiomi |
|---:|---|---|---|---:|---|
| 1 | `Nat.popCount` | — | def | 21 | propext, Quot.sound |
| 2 | `CollatzIslandCompensation.zeroBits` | — | def | 29 | propext, Quot.sound |
| 3 | `CollatzIslandCompensation.bitIslands` | — | def | 32 | propext, Quot.sound |
| 4 | `CollatzIslandCompensation.barrierPotential` | — | def | 35 | propext, Quot.sound |
| 5 | `CollatzIslandCompensation.regPotential` | — | def | 39 | propext, Quot.sound |
| 6 | `CollatzIslandCompensation.acceleratedStep` | — | def | 43 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzIslandCompensation.acceleratedOrbit` | — | def | 47 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzIslandCompensation.Nat.popCount_le_size` | — | lemma | 60 | propext, Quot.sound |
| 9 | `CollatzIslandCompensation.Nat.popCount_bit` | — | lemma | 65 | propext, Quot.sound |
| 10 | `CollatzIslandCompensation.zeroBits_bit` | — | lemma | 78 | propext, Quot.sound |
| 11 | `CollatzIslandCompensation.bitIslands_bit_add_right` | — | lemma | 87 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzIslandCompensation.testBit_transition` | — | theorem | 101 | propext, Quot.sound |
| 13 | `CollatzIslandCompensation.bitIslands_mod_two` | — | theorem | 106 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzIslandCompensation.bitIslands_add_bodd_le_two_popCount` | — | theorem | 116 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzIslandCompensation.bitIslands_le_two_popCount` | — | theorem | 125 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzIslandCompensation.bitIslands_le_two_zeroBits_add_bodd` | — | theorem | 131 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzIslandCompensation.bitIslands_le_two_zeroBits_add_one` | — | theorem | 141 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzIslandCompensation.bitIslands_le_two_zeroBits_add_two` | — | theorem | 148 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzIslandCompensation.exists_internal_double_zero_of_zeroBits_ge_bitIslands` | — | theorem | 158 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzIslandCompensation.exists_internal_double_zero` | — | theorem | 193 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzIslandCompensation.double_zero_at_size` | — | theorem | 200 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzIslandCompensation.internal_pigeonhole_requires_nonzero` | — | theorem | 204 | propext, Quot.sound |
| 23 | `CollatzIslandCompensation.internal_pigeonhole_hypothesis_sharp` | — | theorem | 212 | propext, Classical.choice, Quot.sound |
| 24 | `CollatzIslandCompensation.alternating_sharpness_examples` | — | theorem | 224 | propext, Quot.sound |
| 25 | `CollatzIslandCompensation.double_zero_iff_testBit` | — | theorem | 232 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzIslandCompensation.standardStep` | — | def | 255 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzIslandCompensation.standardOrbit` | — | def | 259 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzIslandCompensation.AcceleratedConverges` | — | def | 262 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzIslandCompensation.StandardConverges` | — | def | 265 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzIslandCompensation.StandardReaches` | — | def | 268 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzIslandCompensation.AcceleratedCollatzConjecture` | — | def | 271 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzIslandCompensation.StandardCollatzConjecture` | — | def | 274 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzIslandCompensation.BoundedPotentialDrop` | — | def | 279 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzIslandCompensation.PotentialDriftHypothesis` | — | def | 284 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzIslandCompensation.RegularizedPotentialDriftHypothesis` | — | def | 288 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzIslandCompensation.acceleratedOrbit_zero` | @[simp] | theorem | 291 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzIslandCompensation.standardOrbit_zero` | @[simp] | theorem | 293 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzIslandCompensation.acceleratedOrbit_succ` | — | theorem | 295 | propext, Classical.choice, Quot.sound |
| 39 | `CollatzIslandCompensation.acceleratedOrbit_add` | — | theorem | 299 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzIslandCompensation.standardOrbit_add` | — | theorem | 304 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzIslandCompensation.acceleratedStep_one` | @[simp] | theorem | 309 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzIslandCompensation.acceleratedStep_two` | @[simp] | theorem | 312 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzIslandCompensation.acceleratedStep_pos` | — | theorem | 316 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzIslandCompensation.acceleratedOrbit_pos` | — | theorem | 326 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzIslandCompensation.standardReaches_refl` | — | theorem | 334 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzIslandCompensation.standardReaches_trans` | — | theorem | 336 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzIslandCompensation.standardOrbit_acceleratedStep` | — | theorem | 344 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzIslandCompensation.standardReaches_acceleratedStep_one_or_two` | — | theorem | 355 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzIslandCompensation.standardReaches_acceleratedStep` | — | theorem | 361 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzIslandCompensation.standardReaches_acceleratedOrbit` | — | theorem | 367 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzIslandCompensation.standardConverges_of_acceleratedConverges` | — | theorem | 376 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzIslandCompensation.acceleratedCollatzConjecture_of_boundedPotentialDrop` | — | theorem | 384 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzIslandCompensation.standardCollatzConjecture_of_boundedPotentialDrop` | — | theorem | 415 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzIslandCompensation.collatzConjectures_of_boundedPotentialDrop` | — | theorem | 423 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzIslandCompensation.acceleratedCollatzConjecture_of_potentialDrift` | — | theorem | 431 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzIslandCompensation.standardCollatzConjecture_of_potentialDrift` | — | theorem | 436 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzIslandCompensation.collatzConjectures_of_regularizedPotentialDrift` | — | theorem | 442 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzIslandCompensation.popCount_zero` | @[simp] | theorem | 450 | propext, Quot.sound |
| 59 | `CollatzIslandCompensation.popCount_bit` | @[simp] | theorem | 452 | propext, Quot.sound |
| 60 | `CollatzIslandCompensation.xor_shiftRight_one_bit` | — | theorem | 461 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzIslandCompensation.bitIslands_zero` | @[simp] | theorem | 468 | propext, Quot.sound |
| 62 | `CollatzIslandCompensation.bitIslands_bit` | — | theorem | 471 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzIslandCompensation.popCount_two_mul` | @[simp] | theorem | 476 | propext, Quot.sound |
| 64 | `CollatzIslandCompensation.bitIslands_two_mul` | — | theorem | 481 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzIslandCompensation.size_two_mul` | @[simp] | theorem | 485 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzIslandCompensation.regPotential_two_mul` | — | theorem | 491 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzIslandCompensation.regPotential_div_two` | — | theorem | 500 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzIslandCompensation.acceleratedStep_of_even` | — | theorem | 506 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzIslandCompensation.regPotential_acceleratedStep_even` | — | theorem | 510 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzIslandCompensation.regPotential_acceleratedStep_even_drop_cases` | — | theorem | 518 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzIslandCompensation.regPotential_acceleratedStep_even_drop_at_least` | — | theorem | 528 | propext, Classical.choice, Quot.sound |
| 72 | `CollatzIslandCompensation.regPotential_acceleratedStep_even_drop_two` | — | theorem | 536 | propext, Classical.choice, Quot.sound |
| 73 | `CollatzIslandCompensation.RequestedRegularizedEvenDrop` | — | def | 543 | propext, Quot.sound |
| 74 | `CollatzIslandCompensation.requestedRegularizedEvenDrop_refuted` | — | theorem | 548 | propext, Classical.choice, Quot.sound |
| 75 | `CollatzIslandCompensation.regPotential_div_two_zero_counterexample` | — | theorem | 556 | propext, Classical.choice, Quot.sound |
| 76 | `CollatzIslandCompensation.regPotential_even_counterexample_values` | — | theorem | 562 | propext, Quot.sound |
| 77 | `CollatzIslandCompensation.hasDoubleZeroAt` | — | def | 578 | propext |
| 78 | `CollatzIslandCompensation.HasInternalDoubleZero` | — | def | 581 | propext, Quot.sound |
| 79 | `CollatzIslandCompensation.hasDoubleZeroAt_iff_testBit` | — | theorem | 585 | propext, Classical.choice, Quot.sound |
| 80 | `CollatzIslandCompensation.zero_leading_zero_edge` | — | theorem | 594 | propext, Quot.sound |
| 81 | `CollatzIslandCompensation.one_leading_zero_edge` | — | theorem | 602 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzIslandCompensation.powers_and_alternating_edge_values` | — | theorem | 612 | propext, Quot.sound |
| 83 | `CollatzIslandCompensation.bitIslands_le_two_zeroBits_refuted` | — | theorem | 620 | propext, Quot.sound |
| 84 | `CollatzIslandCompensation.internal_double_zero_without_strict_excess` | — | theorem | 626 | propext, Quot.sound |
| 85 | `CollatzIslandCompensation.internal_double_zero_does_not_imply_zero_dominance` | — | theorem | 633 | propext, Quot.sound |
| 86 | `CollatzIslandCompensation.regularized_31_61_witness` | — | theorem | 639 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzIslandCompensation.unguarded_regularized_even_recurrence_refuted` | — | theorem | 646 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzIslandCompensation.regularized_w_sub_one_equality_refuted` | — | theorem | 654 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzIslandCompensation.one_step_regularized_global_drift_refuted` | — | theorem | 663 | propext, Classical.choice, Quot.sound |
| 90 | `Nat.popCount_zero` | @[simp] | theorem | 681 | propext, Quot.sound |
| 91 | `Nat.popCount_one` | @[simp] | theorem | 682 | propext, Quot.sound |
| 92 | `Nat.popCount_le_size` | — | theorem | 686 | propext, Quot.sound |
| 93 | `CollatzIslandCompensation.blockStart` | — | def | 696 | propext |
| 94 | `CollatzIslandCompensation.blockEndpoint` | — | def | 699 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzIslandCompensation.smallBlockGrowthWitness` | — | def | 703 | Nessuno |
| 96 | `CollatzIslandCompensation.sizeChange` | — | def | 723 | propext, Quot.sound |
| 97 | `CollatzIslandCompensation.popCountChange` | — | def | 724 | propext, Quot.sound |
| 98 | `CollatzIslandCompensation.zeroBitsChange` | — | def | 725 | propext, Quot.sound |
| 99 | `CollatzIslandCompensation.bitIslandsChange` | — | def | 726 | propext, Quot.sound |
| 100 | `CollatzIslandCompensation.barrierPotentialChange` | — | def | 729 | propext, Quot.sound |
| 101 | `CollatzIslandCompensation.regPotentialChange` | — | def | 733 | propext, Quot.sound |
| 102 | `CollatzIslandCompensation.blockPotentialChange` | — | def | 737 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzIslandCompensation.blockRegPotentialChange` | — | def | 741 | propext, Classical.choice, Quot.sound |
| 104 | `CollatzIslandCompensation.zeroBits_add_popCount` | @[simp] | theorem | 744 | propext, Quot.sound |
| 105 | `CollatzIslandCompensation.barrierPotentialChange_eq` | — | theorem | 749 | propext, Quot.sound |
| 106 | `CollatzIslandCompensation.regPotentialChange_eq` | — | theorem | 757 | propext, Quot.sound |
| 107 | `CollatzIslandCompensation.sizeChange_eq_zeroBitsChange_add_popCountChange` | — | theorem | 766 | propext, Classical.choice, Quot.sound |
| 108 | `CollatzIslandCompensation.barrierPotentialChange_zero_pop` | — | theorem | 777 | propext, Classical.choice, Quot.sound |
| 109 | `CollatzIslandCompensation.regPotentialChange_zero_pop` | — | theorem | 784 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzIslandCompensation.barrierPotentialChange_of_islands_plus_two` | — | theorem | 793 | propext, Classical.choice, Quot.sound |
| 111 | `CollatzIslandCompensation.regPotentialChange_of_islands_plus_two` | — | theorem | 799 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzIslandCompensation.barrierPotential_growth_iff_of_islands_plus_two` | — | theorem | 806 | propext, Classical.choice, Quot.sound |
| 113 | `CollatzIslandCompensation.regPotential_growth_iff_of_islands_plus_two` | — | theorem | 813 | propext, Classical.choice, Quot.sound |
| 114 | `CollatzIslandCompensation.RequestedOneStepIslandZeroCompensation` | — | def | 821 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzIslandCompensation.RequestedBlockIslandZeroCompensation` | — | def | 826 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzIslandCompensation.RequestedGrowthWitnessIslandZeroCompensation` | — | def | 832 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzIslandCompensation.counterexample_35_53` | — | theorem | 839 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzIslandCompensation.OneStepPlusTwoCompensationFailure` | — | def | 851 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzIslandCompensation.oneStep_counterexample_family` | — | theorem | 856 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzIslandCompensation.requestedOneStepIslandZeroCompensation_refuted` | — | theorem | 867 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzIslandCompensation.requestedBlockIslandZeroCompensation_refuted` | — | theorem | 874 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzIslandCompensation.smallBlockGrowthWitness_orbit` | — | theorem | 882 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzIslandCompensation.smallBlockGrowthWitness_growth` | — | theorem | 890 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzIslandCompensation.growthWitness_plusTwo_cases` | — | theorem | 896 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzIslandCompensation.growthWitness_plusTwo_zero_outcomes` | — | theorem | 905 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzIslandCompensation.requestedGrowthWitnessIslandZeroCompensation_refuted` | — | theorem | 912 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzIslandCompensation.named_growth_case_actual` | — | theorem | 921 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzIslandCompensation.named_growth_case_alleged_values_refuted` | — | theorem | 935 | propext, Quot.sound |
| 129 | `CollatzIslandCompensation.blockPotentialChange_decomposition` | — | theorem | 943 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzIslandCompensation.blockPotentialChange_zero_pop_decomposition` | — | theorem | 951 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzIslandCompensation.blockRegPotentialChange_zero_pop_decomposition` | — | theorem | 959 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzIslandCompensation.bitsBeforeDoubleZero` | — | def | 985 | propext |
| 133 | `CollatzIslandCompensation.internalDoubleZeroPrefix` | — | def | 993 | propext, Quot.sound |
| 134 | `CollatzIslandCompensation.internalDoubleZeroPrefixLength` | — | def | 997 | propext, Quot.sound |
| 135 | `CollatzIslandCompensation.bitsValueMSB` | — | def | 1001 | Nessuno |
| 136 | `CollatzIslandCompensation.internalDoubleZeroPrefixValue` | — | def | 1005 | propext, Quot.sound |
| 137 | `CollatzIslandCompensation.prefixShortens` | — | def | 1010 | propext, Quot.sound |
| 138 | `CollatzIslandCompensation.decidablePrefixShortens` | — | instance | 1015 | propext, Quot.sound |
| 139 | `CollatzIslandCompensation.regularizedBlockChange` | — | def | 1020 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzIslandCompensation.RequestedRegularizedDescentOrPrefixShortening` | — | def | 1025 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzIslandCompensation.smallBlockGrowthRegValues` | — | def | 1034 | Nessuno |
| 142 | `CollatzIslandCompensation.smallBlockGrowthPrefixLengths` | — | def | 1054 | Nessuno |
| 143 | `CollatzIslandCompensation.smallBlockGrowthDisjunctionFailures` | — | def | 1074 | Nessuno |
| 144 | `CollatzIslandCompensation.RequestedGrowthWitnessDescentOrPrefixShortening` | — | def | 1078 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzIslandCompensation.prefix_edge_examples` | — | theorem | 1088 | propext, Quot.sound |
| 146 | `CollatzIslandCompensation.smallBlockGrowth_regularized_values` | — | theorem | 1099 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzIslandCompensation.smallBlockGrowth_prefix_lengths` | — | theorem | 1108 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzIslandCompensation.smallBlockGrowth_descent_or_prefixShortening_iff` | — | theorem | 1119 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzIslandCompensation.growthWitness_2_2_counterexample` | — | theorem | 1131 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzIslandCompensation.requestedGrowthWitnessDescentOrPrefixShortening_refuted` | — | theorem | 1142 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzIslandCompensation.regularized_growth_and_prefix_lengthening_79_202` | — | theorem | 1154 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzIslandCompensation.requestedRegularizedDescentOrPrefixShortening_refuted` | — | theorem | 1164 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzIslandCompensation.named_growth_case_canonical_values` | — | theorem | 1175 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzIslandCompensation.named_growth_case_claimed_values_refuted` | — | theorem | 1191 | propext, Quot.sound |
| 155 | `CollatzIslandCompensation.RegDropWithin` | @[reducible] | def | 1210 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzIslandCompensation.RegWorks` | @[reducible] | def | 1215 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzIslandCompensation.regDropWithin_mono` | — | theorem | 1219 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzIslandCompensation.reg_n27_no_drop_within_c12` | — | theorem | 1227 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzIslandCompensation.reg_n27_first_drop` | — | theorem | 1231 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzIslandCompensation.reg_n31_no_drop_within_c12` | — | theorem | 1239 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzIslandCompensation.reg_n31_first_drop` | — | theorem | 1243 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzIslandCompensation.finite_reg_c12_refuted` | — | theorem | 1251 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzIslandCompensation.global_reg_c12_refuted` | — | theorem | 1256 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzIslandCompensation.reg_audit_chunk_000` | — | theorem | 1262 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzIslandCompensation.reg_audit_chunk_001` | — | theorem | 1523 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzIslandCompensation.reg_audit_chunk_002` | — | theorem | 1787 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzIslandCompensation.reg_audit_chunk_003` | — | theorem | 2051 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzIslandCompensation.reg_audit_chunk_004` | — | theorem | 2315 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzIslandCompensation.reg_audit_chunk_005` | — | theorem | 2579 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzIslandCompensation.reg_audit_chunk_006` | — | theorem | 2843 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzIslandCompensation.reg_audit_chunk_007` | — | theorem | 3107 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzIslandCompensation.reg_audit_chunk_008` | — | theorem | 3371 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzIslandCompensation.reg_audit_chunk_009` | — | theorem | 3635 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzIslandCompensation.reg_audit_chunk_010` | — | theorem | 3899 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzIslandCompensation.reg_audit_chunk_011` | — | theorem | 4163 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzIslandCompensation.reg_audit_chunk_012` | — | theorem | 4427 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzIslandCompensation.reg_audit_chunk_013` | — | theorem | 4691 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzIslandCompensation.reg_audit_chunk_014` | — | theorem | 4955 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzIslandCompensation.reg_audit_chunk_015` | — | theorem | 5219 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzIslandCompensation.reg_audit_chunk_016` | — | theorem | 5483 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzIslandCompensation.reg_audit_chunk_017` | — | theorem | 5747 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzIslandCompensation.reg_audit_chunk_018` | — | theorem | 6011 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzIslandCompensation.reg_audit_chunk_019` | — | theorem | 6275 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzIslandCompensation.reg_audit_chunk_020` | — | theorem | 6539 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzIslandCompensation.reg_audit_chunk_021` | — | theorem | 6803 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzIslandCompensation.reg_audit_chunk_022` | — | theorem | 7067 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzIslandCompensation.reg_audit_chunk_023` | — | theorem | 7331 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzIslandCompensation.reg_audit_chunk_024` | — | theorem | 7595 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzIslandCompensation.reg_audit_chunk_025` | — | theorem | 7859 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzIslandCompensation.reg_audit_chunk_026` | — | theorem | 8123 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzIslandCompensation.reg_audit_chunk_027` | — | theorem | 8387 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzIslandCompensation.reg_audit_chunk_028` | — | theorem | 8651 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzIslandCompensation.reg_audit_chunk_029` | — | theorem | 8915 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzIslandCompensation.reg_audit_chunk_030` | — | theorem | 9179 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzIslandCompensation.reg_audit_chunk_031` | — | theorem | 9443 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzIslandCompensation.reg_audit_chunk_032` | — | theorem | 9707 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzIslandCompensation.reg_audit_chunk_033` | — | theorem | 9971 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzIslandCompensation.reg_audit_chunk_034` | — | theorem | 10235 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzIslandCompensation.reg_audit_chunk_035` | — | theorem | 10499 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzIslandCompensation.reg_audit_chunk_036` | — | theorem | 10763 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzIslandCompensation.reg_audit_chunk_037` | — | theorem | 11027 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzIslandCompensation.reg_audit_chunk_038` | — | theorem | 11291 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzIslandCompensation.reg_audit_chunk_039` | — | theorem | 11555 | propext, Classical.choice, Quot.sound |
| 204 | `CollatzIslandCompensation.reg_audit_chunk_040` | — | theorem | 11819 | propext, Classical.choice, Quot.sound |
| 205 | `CollatzIslandCompensation.reg_audit_chunk_041` | — | theorem | 12083 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzIslandCompensation.reg_audit_chunk_042` | — | theorem | 12347 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzIslandCompensation.reg_audit_chunk_043` | — | theorem | 12611 | propext, Classical.choice, Quot.sound |
| 208 | `CollatzIslandCompensation.reg_audit_chunk_044` | — | theorem | 12875 | propext, Classical.choice, Quot.sound |
| 209 | `CollatzIslandCompensation.reg_audit_chunk_045` | — | theorem | 13139 | propext, Classical.choice, Quot.sound |
| 210 | `CollatzIslandCompensation.reg_audit_chunk_046` | — | theorem | 13403 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzIslandCompensation.reg_audit_chunk_047` | — | theorem | 13667 | propext, Classical.choice, Quot.sound |
| 212 | `CollatzIslandCompensation.reg_audit_chunk_048` | — | theorem | 13931 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzIslandCompensation.reg_audit_chunk_049` | — | theorem | 14195 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzIslandCompensation.reg_audit_chunk_050` | — | theorem | 14459 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzIslandCompensation.reg_audit_chunk_051` | — | theorem | 14723 | propext, Classical.choice, Quot.sound |
| 216 | `CollatzIslandCompensation.reg_audit_chunk_052` | — | theorem | 14987 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzIslandCompensation.reg_audit_chunk_053` | — | theorem | 15251 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzIslandCompensation.reg_audit_chunk_054` | — | theorem | 15515 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzIslandCompensation.reg_audit_chunk_055` | — | theorem | 15779 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzIslandCompensation.reg_audit_chunk_056` | — | theorem | 16043 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzIslandCompensation.reg_audit_chunk_057` | — | theorem | 16307 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzIslandCompensation.reg_audit_chunk_058` | — | theorem | 16571 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzIslandCompensation.reg_audit_chunk_059` | — | theorem | 16835 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzIslandCompensation.reg_audit_chunk_060` | — | theorem | 17099 | propext, Classical.choice, Quot.sound |
| 225 | `CollatzIslandCompensation.reg_audit_chunk_061` | — | theorem | 17363 | propext, Classical.choice, Quot.sound |
| 226 | `CollatzIslandCompensation.reg_audit_chunk_062` | — | theorem | 17627 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzIslandCompensation.reg_audit_chunk_063` | — | theorem | 17891 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzIslandCompensation.reg_audit_chunk_064` | — | theorem | 18155 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzIslandCompensation.reg_audit_chunk_065` | — | theorem | 18419 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzIslandCompensation.reg_audit_chunk_066` | — | theorem | 18683 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzIslandCompensation.reg_audit_chunk_067` | — | theorem | 18947 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzIslandCompensation.reg_audit_chunk_068` | — | theorem | 19211 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzIslandCompensation.reg_audit_chunk_069` | — | theorem | 19475 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzIslandCompensation.reg_audit_chunk_070` | — | theorem | 19739 | propext, Classical.choice, Quot.sound |
| 235 | `CollatzIslandCompensation.reg_audit_chunk_071` | — | theorem | 20003 | propext, Classical.choice, Quot.sound |
| 236 | `CollatzIslandCompensation.reg_audit_chunk_072` | — | theorem | 20267 | propext, Classical.choice, Quot.sound |
| 237 | `CollatzIslandCompensation.reg_audit_chunk_073` | — | theorem | 20531 | propext, Classical.choice, Quot.sound |
| 238 | `CollatzIslandCompensation.reg_audit_chunk_074` | — | theorem | 20795 | propext, Classical.choice, Quot.sound |
| 239 | `CollatzIslandCompensation.reg_audit_chunk_075` | — | theorem | 21059 | propext, Classical.choice, Quot.sound |
| 240 | `CollatzIslandCompensation.reg_audit_chunk_076` | — | theorem | 21323 | propext, Classical.choice, Quot.sound |
| 241 | `CollatzIslandCompensation.reg_audit_chunk_077` | — | theorem | 21587 | propext, Classical.choice, Quot.sound |
| 242 | `CollatzIslandCompensation.reg_audit_chunk_078` | — | theorem | 21851 | propext, Classical.choice, Quot.sound |
| 243 | `CollatzIslandCompensation.reg_audit_chunk_079` | — | theorem | 22115 | propext, Classical.choice, Quot.sound |
| 244 | `CollatzIslandCompensation.reg_audit_chunk_080` | — | theorem | 22379 | propext, Classical.choice, Quot.sound |
| 245 | `CollatzIslandCompensation.reg_audit_chunk_081` | — | theorem | 22643 | propext, Classical.choice, Quot.sound |
| 246 | `CollatzIslandCompensation.reg_audit_chunk_082` | — | theorem | 22907 | propext, Classical.choice, Quot.sound |
| 247 | `CollatzIslandCompensation.reg_audit_chunk_083` | — | theorem | 23171 | propext, Classical.choice, Quot.sound |
| 248 | `CollatzIslandCompensation.reg_audit_chunk_084` | — | theorem | 23435 | propext, Classical.choice, Quot.sound |
| 249 | `CollatzIslandCompensation.reg_audit_chunk_085` | — | theorem | 23699 | propext, Classical.choice, Quot.sound |
| 250 | `CollatzIslandCompensation.reg_audit_chunk_086` | — | theorem | 23963 | propext, Classical.choice, Quot.sound |
| 251 | `CollatzIslandCompensation.reg_audit_chunk_087` | — | theorem | 24227 | propext, Classical.choice, Quot.sound |
| 252 | `CollatzIslandCompensation.reg_audit_chunk_088` | — | theorem | 24491 | propext, Classical.choice, Quot.sound |
| 253 | `CollatzIslandCompensation.reg_audit_chunk_089` | — | theorem | 24755 | propext, Classical.choice, Quot.sound |
| 254 | `CollatzIslandCompensation.reg_audit_chunk_090` | — | theorem | 25019 | propext, Classical.choice, Quot.sound |
| 255 | `CollatzIslandCompensation.reg_audit_chunk_091` | — | theorem | 25283 | propext, Classical.choice, Quot.sound |
| 256 | `CollatzIslandCompensation.reg_audit_chunk_092` | — | theorem | 25547 | propext, Classical.choice, Quot.sound |
| 257 | `CollatzIslandCompensation.reg_audit_chunk_093` | — | theorem | 25811 | propext, Classical.choice, Quot.sound |
| 258 | `CollatzIslandCompensation.reg_audit_chunk_094` | — | theorem | 26075 | propext, Classical.choice, Quot.sound |
| 259 | `CollatzIslandCompensation.reg_audit_chunk_095` | — | theorem | 26339 | propext, Classical.choice, Quot.sound |
| 260 | `CollatzIslandCompensation.reg_audit_chunk_096` | — | theorem | 26603 | propext, Classical.choice, Quot.sound |
| 261 | `CollatzIslandCompensation.reg_audit_chunk_097` | — | theorem | 26867 | propext, Classical.choice, Quot.sound |
| 262 | `CollatzIslandCompensation.reg_audit_chunk_098` | — | theorem | 27131 | propext, Classical.choice, Quot.sound |
| 263 | `CollatzIslandCompensation.reg_audit_chunk_099` | — | theorem | 27395 | propext, Classical.choice, Quot.sound |
| 264 | `CollatzIslandCompensation.reg_audit_chunk_100` | — | theorem | 27659 | propext, Classical.choice, Quot.sound |
| 265 | `CollatzIslandCompensation.reg_audit_chunk_101` | — | theorem | 27923 | propext, Classical.choice, Quot.sound |
| 266 | `CollatzIslandCompensation.reg_audit_chunk_102` | — | theorem | 28187 | propext, Classical.choice, Quot.sound |
| 267 | `CollatzIslandCompensation.reg_audit_chunk_103` | — | theorem | 28451 | propext, Classical.choice, Quot.sound |
| 268 | `CollatzIslandCompensation.reg_audit_chunk_104` | — | theorem | 28715 | propext, Classical.choice, Quot.sound |
| 269 | `CollatzIslandCompensation.reg_audit_chunk_105` | — | theorem | 28979 | propext, Classical.choice, Quot.sound |
| 270 | `CollatzIslandCompensation.reg_audit_chunk_106` | — | theorem | 29243 | propext, Classical.choice, Quot.sound |
| 271 | `CollatzIslandCompensation.reg_audit_chunk_107` | — | theorem | 29507 | propext, Classical.choice, Quot.sound |
| 272 | `CollatzIslandCompensation.reg_audit_chunk_108` | — | theorem | 29771 | propext, Classical.choice, Quot.sound |
| 273 | `CollatzIslandCompensation.reg_audit_chunk_109` | — | theorem | 30035 | propext, Classical.choice, Quot.sound |
| 274 | `CollatzIslandCompensation.reg_audit_chunk_110` | — | theorem | 30299 | propext, Classical.choice, Quot.sound |
| 275 | `CollatzIslandCompensation.reg_audit_chunk_111` | — | theorem | 30563 | propext, Classical.choice, Quot.sound |
| 276 | `CollatzIslandCompensation.reg_audit_chunk_112` | — | theorem | 30827 | propext, Classical.choice, Quot.sound |
| 277 | `CollatzIslandCompensation.reg_audit_chunk_113` | — | theorem | 31091 | propext, Classical.choice, Quot.sound |
| 278 | `CollatzIslandCompensation.reg_audit_chunk_114` | — | theorem | 31355 | propext, Classical.choice, Quot.sound |
| 279 | `CollatzIslandCompensation.reg_audit_chunk_115` | — | theorem | 31619 | propext, Classical.choice, Quot.sound |
| 280 | `CollatzIslandCompensation.reg_audit_chunk_116` | — | theorem | 31883 | propext, Classical.choice, Quot.sound |
| 281 | `CollatzIslandCompensation.reg_audit_chunk_117` | — | theorem | 32147 | propext, Classical.choice, Quot.sound |
| 282 | `CollatzIslandCompensation.reg_audit_chunk_118` | — | theorem | 32411 | propext, Classical.choice, Quot.sound |
| 283 | `CollatzIslandCompensation.reg_audit_chunk_119` | — | theorem | 32675 | propext, Classical.choice, Quot.sound |
| 284 | `CollatzIslandCompensation.reg_audit_chunk_120` | — | theorem | 32939 | propext, Classical.choice, Quot.sound |
| 285 | `CollatzIslandCompensation.reg_audit_chunk_121` | — | theorem | 33203 | propext, Classical.choice, Quot.sound |
| 286 | `CollatzIslandCompensation.reg_audit_chunk_122` | — | theorem | 33467 | propext, Classical.choice, Quot.sound |
| 287 | `CollatzIslandCompensation.reg_audit_chunk_123` | — | theorem | 33731 | propext, Classical.choice, Quot.sound |
| 288 | `CollatzIslandCompensation.reg_audit_chunk_124` | — | theorem | 33995 | propext, Classical.choice, Quot.sound |
| 289 | `CollatzIslandCompensation.reg_audit_chunk_125` | — | theorem | 34259 | propext, Classical.choice, Quot.sound |
| 290 | `CollatzIslandCompensation.reg_audit_chunk_126` | — | theorem | 34523 | propext, Classical.choice, Quot.sound |
| 291 | `CollatzIslandCompensation.reg_audit_chunk_127` | — | theorem | 34787 | propext, Classical.choice, Quot.sound |
| 292 | `CollatzIslandCompensation.reg_audit_chunk_128` | — | theorem | 35051 | propext, Classical.choice, Quot.sound |
| 293 | `CollatzIslandCompensation.reg_audit_chunk_129` | — | theorem | 35315 | propext, Classical.choice, Quot.sound |
| 294 | `CollatzIslandCompensation.reg_audit_chunk_130` | — | theorem | 35579 | propext, Classical.choice, Quot.sound |
| 295 | `CollatzIslandCompensation.reg_audit_chunk_131` | — | theorem | 35843 | propext, Classical.choice, Quot.sound |
| 296 | `CollatzIslandCompensation.reg_audit_chunk_132` | — | theorem | 36107 | propext, Classical.choice, Quot.sound |
| 297 | `CollatzIslandCompensation.reg_audit_chunk_133` | — | theorem | 36371 | propext, Classical.choice, Quot.sound |
| 298 | `CollatzIslandCompensation.reg_audit_chunk_134` | — | theorem | 36635 | propext, Classical.choice, Quot.sound |
| 299 | `CollatzIslandCompensation.reg_audit_chunk_135` | — | theorem | 36899 | propext, Classical.choice, Quot.sound |
| 300 | `CollatzIslandCompensation.reg_audit_chunk_136` | — | theorem | 37163 | propext, Classical.choice, Quot.sound |
| 301 | `CollatzIslandCompensation.reg_audit_chunk_137` | — | theorem | 37427 | propext, Classical.choice, Quot.sound |
| 302 | `CollatzIslandCompensation.reg_audit_chunk_138` | — | theorem | 37691 | propext, Classical.choice, Quot.sound |
| 303 | `CollatzIslandCompensation.reg_audit_chunk_139` | — | theorem | 37955 | propext, Classical.choice, Quot.sound |
| 304 | `CollatzIslandCompensation.reg_audit_chunk_140` | — | theorem | 38219 | propext, Classical.choice, Quot.sound |
| 305 | `CollatzIslandCompensation.reg_audit_chunk_141` | — | theorem | 38483 | propext, Classical.choice, Quot.sound |
| 306 | `CollatzIslandCompensation.reg_audit_chunk_142` | — | theorem | 38747 | propext, Classical.choice, Quot.sound |
| 307 | `CollatzIslandCompensation.reg_audit_chunk_143` | — | theorem | 39011 | propext, Classical.choice, Quot.sound |
| 308 | `CollatzIslandCompensation.reg_audit_chunk_144` | — | theorem | 39275 | propext, Classical.choice, Quot.sound |
| 309 | `CollatzIslandCompensation.reg_audit_chunk_145` | — | theorem | 39539 | propext, Classical.choice, Quot.sound |
| 310 | `CollatzIslandCompensation.reg_audit_chunk_146` | — | theorem | 39803 | propext, Classical.choice, Quot.sound |
| 311 | `CollatzIslandCompensation.reg_audit_chunk_147` | — | theorem | 40067 | propext, Classical.choice, Quot.sound |
| 312 | `CollatzIslandCompensation.reg_audit_chunk_148` | — | theorem | 40331 | propext, Classical.choice, Quot.sound |
| 313 | `CollatzIslandCompensation.reg_audit_chunk_149` | — | theorem | 40595 | propext, Classical.choice, Quot.sound |
| 314 | `CollatzIslandCompensation.reg_audit_chunk_150` | — | theorem | 40859 | propext, Classical.choice, Quot.sound |
| 315 | `CollatzIslandCompensation.reg_audit_chunk_151` | — | theorem | 41123 | propext, Classical.choice, Quot.sound |
| 316 | `CollatzIslandCompensation.reg_audit_chunk_152` | — | theorem | 41387 | propext, Classical.choice, Quot.sound |
| 317 | `CollatzIslandCompensation.reg_audit_chunk_153` | — | theorem | 41651 | propext, Classical.choice, Quot.sound |
| 318 | `CollatzIslandCompensation.reg_audit_chunk_154` | — | theorem | 41915 | propext, Classical.choice, Quot.sound |
| 319 | `CollatzIslandCompensation.reg_audit_chunk_155` | — | theorem | 42179 | propext, Classical.choice, Quot.sound |
| 320 | `CollatzIslandCompensation.reg_audit_chunk_156` | — | theorem | 42443 | propext, Classical.choice, Quot.sound |
| 321 | `CollatzIslandCompensation.reg_audit_chunk_157` | — | theorem | 42707 | propext, Classical.choice, Quot.sound |
| 322 | `CollatzIslandCompensation.reg_audit_chunk_158` | — | theorem | 42971 | propext, Classical.choice, Quot.sound |
| 323 | `CollatzIslandCompensation.reg_audit_chunk_159` | — | theorem | 43235 | propext, Classical.choice, Quot.sound |
| 324 | `CollatzIslandCompensation.reg_audit_chunk_160` | — | theorem | 43499 | propext, Classical.choice, Quot.sound |
| 325 | `CollatzIslandCompensation.reg_audit_chunk_161` | — | theorem | 43763 | propext, Classical.choice, Quot.sound |
| 326 | `CollatzIslandCompensation.reg_audit_chunk_162` | — | theorem | 44027 | propext, Classical.choice, Quot.sound |
| 327 | `CollatzIslandCompensation.reg_audit_chunk_163` | — | theorem | 44291 | propext, Classical.choice, Quot.sound |
| 328 | `CollatzIslandCompensation.reg_audit_chunk_164` | — | theorem | 44555 | propext, Classical.choice, Quot.sound |
| 329 | `CollatzIslandCompensation.reg_audit_chunk_165` | — | theorem | 44819 | propext, Classical.choice, Quot.sound |
| 330 | `CollatzIslandCompensation.reg_audit_chunk_166` | — | theorem | 45083 | propext, Classical.choice, Quot.sound |
| 331 | `CollatzIslandCompensation.reg_audit_chunk_167` | — | theorem | 45347 | propext, Classical.choice, Quot.sound |
| 332 | `CollatzIslandCompensation.reg_audit_chunk_168` | — | theorem | 45611 | propext, Classical.choice, Quot.sound |
| 333 | `CollatzIslandCompensation.reg_audit_chunk_169` | — | theorem | 45875 | propext, Classical.choice, Quot.sound |
| 334 | `CollatzIslandCompensation.reg_audit_chunk_170` | — | theorem | 46139 | propext, Classical.choice, Quot.sound |
| 335 | `CollatzIslandCompensation.reg_audit_chunk_171` | — | theorem | 46403 | propext, Classical.choice, Quot.sound |
| 336 | `CollatzIslandCompensation.reg_audit_chunk_172` | — | theorem | 46667 | propext, Classical.choice, Quot.sound |
| 337 | `CollatzIslandCompensation.reg_audit_chunk_173` | — | theorem | 46931 | propext, Classical.choice, Quot.sound |
| 338 | `CollatzIslandCompensation.reg_audit_chunk_174` | — | theorem | 47195 | propext, Classical.choice, Quot.sound |
| 339 | `CollatzIslandCompensation.reg_audit_chunk_175` | — | theorem | 47459 | propext, Classical.choice, Quot.sound |
| 340 | `CollatzIslandCompensation.reg_audit_chunk_176` | — | theorem | 47723 | propext, Classical.choice, Quot.sound |
| 341 | `CollatzIslandCompensation.reg_audit_chunk_177` | — | theorem | 47987 | propext, Classical.choice, Quot.sound |
| 342 | `CollatzIslandCompensation.reg_audit_chunk_178` | — | theorem | 48251 | propext, Classical.choice, Quot.sound |
| 343 | `CollatzIslandCompensation.reg_audit_chunk_179` | — | theorem | 48515 | propext, Classical.choice, Quot.sound |
| 344 | `CollatzIslandCompensation.reg_audit_chunk_180` | — | theorem | 48779 | propext, Classical.choice, Quot.sound |
| 345 | `CollatzIslandCompensation.reg_audit_chunk_181` | — | theorem | 49043 | propext, Classical.choice, Quot.sound |
| 346 | `CollatzIslandCompensation.reg_audit_chunk_182` | — | theorem | 49307 | propext, Classical.choice, Quot.sound |
| 347 | `CollatzIslandCompensation.reg_audit_chunk_183` | — | theorem | 49571 | propext, Classical.choice, Quot.sound |
| 348 | `CollatzIslandCompensation.reg_audit_chunk_184` | — | theorem | 49835 | propext, Classical.choice, Quot.sound |
| 349 | `CollatzIslandCompensation.reg_audit_chunk_185` | — | theorem | 50099 | propext, Classical.choice, Quot.sound |
| 350 | `CollatzIslandCompensation.reg_audit_chunk_186` | — | theorem | 50363 | propext, Classical.choice, Quot.sound |
| 351 | `CollatzIslandCompensation.reg_audit_chunk_187` | — | theorem | 50627 | propext, Classical.choice, Quot.sound |
| 352 | `CollatzIslandCompensation.reg_audit_chunk_188` | — | theorem | 50891 | propext, Classical.choice, Quot.sound |
| 353 | `CollatzIslandCompensation.reg_audit_chunk_189` | — | theorem | 51155 | propext, Classical.choice, Quot.sound |
| 354 | `CollatzIslandCompensation.reg_audit_chunk_190` | — | theorem | 51419 | propext, Classical.choice, Quot.sound |
| 355 | `CollatzIslandCompensation.reg_audit_chunk_191` | — | theorem | 51683 | propext, Classical.choice, Quot.sound |
| 356 | `CollatzIslandCompensation.reg_audit_chunk_192` | — | theorem | 51947 | propext, Classical.choice, Quot.sound |
| 357 | `CollatzIslandCompensation.reg_audit_chunk_193` | — | theorem | 52211 | propext, Classical.choice, Quot.sound |
| 358 | `CollatzIslandCompensation.reg_audit_chunk_194` | — | theorem | 52475 | propext, Classical.choice, Quot.sound |
| 359 | `CollatzIslandCompensation.reg_audit_chunk_195` | — | theorem | 52739 | propext, Classical.choice, Quot.sound |
| 360 | `CollatzIslandCompensation.reg_audit_chunk_196` | — | theorem | 53003 | propext, Classical.choice, Quot.sound |
| 361 | `CollatzIslandCompensation.reg_audit_chunk_197` | — | theorem | 53267 | propext, Classical.choice, Quot.sound |
| 362 | `CollatzIslandCompensation.reg_audit_chunk_198` | — | theorem | 53531 | propext, Classical.choice, Quot.sound |
| 363 | `CollatzIslandCompensation.reg_audit_chunk_199` | — | theorem | 53795 | propext, Classical.choice, Quot.sound |
| 364 | `CollatzIslandCompensation.reg_audit_chunk_200` | — | theorem | 54059 | propext, Classical.choice, Quot.sound |
| 365 | `CollatzIslandCompensation.reg_audit_chunk_201` | — | theorem | 54323 | propext, Classical.choice, Quot.sound |
| 366 | `CollatzIslandCompensation.reg_audit_chunk_202` | — | theorem | 54587 | propext, Classical.choice, Quot.sound |
| 367 | `CollatzIslandCompensation.reg_audit_chunk_203` | — | theorem | 54851 | propext, Classical.choice, Quot.sound |
| 368 | `CollatzIslandCompensation.reg_audit_chunk_204` | — | theorem | 55115 | propext, Classical.choice, Quot.sound |
| 369 | `CollatzIslandCompensation.reg_audit_chunk_205` | — | theorem | 55379 | propext, Classical.choice, Quot.sound |
| 370 | `CollatzIslandCompensation.reg_audit_chunk_206` | — | theorem | 55643 | propext, Classical.choice, Quot.sound |
| 371 | `CollatzIslandCompensation.reg_audit_chunk_207` | — | theorem | 55907 | propext, Classical.choice, Quot.sound |
| 372 | `CollatzIslandCompensation.reg_audit_chunk_208` | — | theorem | 56171 | propext, Classical.choice, Quot.sound |
| 373 | `CollatzIslandCompensation.reg_audit_chunk_209` | — | theorem | 56435 | propext, Classical.choice, Quot.sound |
| 374 | `CollatzIslandCompensation.reg_audit_chunk_210` | — | theorem | 56699 | propext, Classical.choice, Quot.sound |
| 375 | `CollatzIslandCompensation.reg_audit_chunk_211` | — | theorem | 56963 | propext, Classical.choice, Quot.sound |
| 376 | `CollatzIslandCompensation.reg_audit_chunk_212` | — | theorem | 57227 | propext, Classical.choice, Quot.sound |
| 377 | `CollatzIslandCompensation.reg_audit_chunk_213` | — | theorem | 57491 | propext, Classical.choice, Quot.sound |
| 378 | `CollatzIslandCompensation.reg_audit_chunk_214` | — | theorem | 57755 | propext, Classical.choice, Quot.sound |
| 379 | `CollatzIslandCompensation.reg_audit_chunk_215` | — | theorem | 58019 | propext, Classical.choice, Quot.sound |
| 380 | `CollatzIslandCompensation.reg_audit_chunk_216` | — | theorem | 58283 | propext, Classical.choice, Quot.sound |
| 381 | `CollatzIslandCompensation.reg_audit_chunk_217` | — | theorem | 58547 | propext, Classical.choice, Quot.sound |
| 382 | `CollatzIslandCompensation.reg_audit_chunk_218` | — | theorem | 58811 | propext, Classical.choice, Quot.sound |
| 383 | `CollatzIslandCompensation.reg_audit_chunk_219` | — | theorem | 59075 | propext, Classical.choice, Quot.sound |
| 384 | `CollatzIslandCompensation.reg_audit_chunk_220` | — | theorem | 59339 | propext, Classical.choice, Quot.sound |
| 385 | `CollatzIslandCompensation.reg_audit_chunk_221` | — | theorem | 59603 | propext, Classical.choice, Quot.sound |
| 386 | `CollatzIslandCompensation.reg_audit_chunk_222` | — | theorem | 59867 | propext, Classical.choice, Quot.sound |
| 387 | `CollatzIslandCompensation.reg_audit_chunk_223` | — | theorem | 60131 | propext, Classical.choice, Quot.sound |
| 388 | `CollatzIslandCompensation.reg_audit_chunk_224` | — | theorem | 60395 | propext, Classical.choice, Quot.sound |
| 389 | `CollatzIslandCompensation.reg_audit_chunk_225` | — | theorem | 60659 | propext, Classical.choice, Quot.sound |
| 390 | `CollatzIslandCompensation.reg_audit_chunk_226` | — | theorem | 60923 | propext, Classical.choice, Quot.sound |
| 391 | `CollatzIslandCompensation.reg_audit_chunk_227` | — | theorem | 61187 | propext, Classical.choice, Quot.sound |
| 392 | `CollatzIslandCompensation.reg_audit_chunk_228` | — | theorem | 61451 | propext, Classical.choice, Quot.sound |
| 393 | `CollatzIslandCompensation.reg_audit_chunk_229` | — | theorem | 61715 | propext, Classical.choice, Quot.sound |
| 394 | `CollatzIslandCompensation.reg_audit_chunk_230` | — | theorem | 61979 | propext, Classical.choice, Quot.sound |
| 395 | `CollatzIslandCompensation.reg_audit_chunk_231` | — | theorem | 62243 | propext, Classical.choice, Quot.sound |
| 396 | `CollatzIslandCompensation.reg_audit_chunk_232` | — | theorem | 62507 | propext, Classical.choice, Quot.sound |
| 397 | `CollatzIslandCompensation.reg_audit_chunk_233` | — | theorem | 62771 | propext, Classical.choice, Quot.sound |
| 398 | `CollatzIslandCompensation.reg_audit_chunk_234` | — | theorem | 63035 | propext, Classical.choice, Quot.sound |
| 399 | `CollatzIslandCompensation.reg_audit_chunk_235` | — | theorem | 63299 | propext, Classical.choice, Quot.sound |
| 400 | `CollatzIslandCompensation.reg_audit_chunk_236` | — | theorem | 63563 | propext, Classical.choice, Quot.sound |
| 401 | `CollatzIslandCompensation.reg_audit_chunk_237` | — | theorem | 63827 | propext, Classical.choice, Quot.sound |
| 402 | `CollatzIslandCompensation.reg_audit_chunk_238` | — | theorem | 64091 | propext, Classical.choice, Quot.sound |
| 403 | `CollatzIslandCompensation.reg_audit_chunk_239` | — | theorem | 64355 | propext, Classical.choice, Quot.sound |
| 404 | `CollatzIslandCompensation.reg_audit_chunk_240` | — | theorem | 64619 | propext, Classical.choice, Quot.sound |
| 405 | `CollatzIslandCompensation.reg_audit_chunk_241` | — | theorem | 64883 | propext, Classical.choice, Quot.sound |
| 406 | `CollatzIslandCompensation.reg_audit_chunk_242` | — | theorem | 65147 | propext, Classical.choice, Quot.sound |
| 407 | `CollatzIslandCompensation.reg_audit_chunk_243` | — | theorem | 65411 | propext, Classical.choice, Quot.sound |
| 408 | `CollatzIslandCompensation.reg_audit_chunk_244` | — | theorem | 65675 | propext, Classical.choice, Quot.sound |
| 409 | `CollatzIslandCompensation.reg_audit_chunk_245` | — | theorem | 65939 | propext, Classical.choice, Quot.sound |
| 410 | `CollatzIslandCompensation.reg_audit_chunk_246` | — | theorem | 66203 | propext, Classical.choice, Quot.sound |
| 411 | `CollatzIslandCompensation.reg_audit_chunk_247` | — | theorem | 66467 | propext, Classical.choice, Quot.sound |
| 412 | `CollatzIslandCompensation.reg_audit_chunk_248` | — | theorem | 66731 | propext, Classical.choice, Quot.sound |
| 413 | `CollatzIslandCompensation.reg_audit_chunk_249` | — | theorem | 66995 | propext, Classical.choice, Quot.sound |
| 414 | `CollatzIslandCompensation.reg_audit_chunk_250` | — | theorem | 67259 | propext, Classical.choice, Quot.sound |
| 415 | `CollatzIslandCompensation.reg_audit_chunk_251` | — | theorem | 67523 | propext, Classical.choice, Quot.sound |
| 416 | `CollatzIslandCompensation.reg_audit_chunk_252` | — | theorem | 67787 | propext, Classical.choice, Quot.sound |
| 417 | `CollatzIslandCompensation.reg_audit_chunk_253` | — | theorem | 68051 | propext, Classical.choice, Quot.sound |
| 418 | `CollatzIslandCompensation.reg_audit_chunk_254` | — | theorem | 68315 | propext, Classical.choice, Quot.sound |
| 419 | `CollatzIslandCompensation.reg_audit_chunk_255` | — | theorem | 68579 | propext, Classical.choice, Quot.sound |
| 420 | `CollatzIslandCompensation.finite_reg_c13` | — | theorem | 68843 | propext, Classical.choice, Quot.sound |
| 421 | `CollatzIslandCompensation.finite_reg_c13_sharp` | — | theorem | 69109 | propext, Classical.choice, Quot.sound |
| 422 | `CollatzIslandCompensation.finite_reg_c13_lower` | — | theorem | 69112 | propext, Classical.choice, Quot.sound |
| 423 | `CollatzIslandCompensation.finite_reg_c13_isLeast` | — | theorem | 69118 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
