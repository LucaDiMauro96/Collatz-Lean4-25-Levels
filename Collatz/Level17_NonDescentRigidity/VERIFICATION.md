# Verification — Level 17 Non-Descent Rigidity

## Identità del sorgente

- File: `Collatz/Level17_NonDescentRigidity/CollatzNonDescentRigidity.lean`.
- Lunghezza: 2571 linee; 106186 byte.
- SHA-256: `a50e422f13033d513e1879ec3c2fd115f2cef1ef769dc9308b560f89687ebf5b`.
- Solo `import Mathlib`; `warningAsError true`; `autoImplicit false`.
- `maxRecDepth 100000` e `maxHeartbeats 1600000` regolano elaborazione/riduzione ordinaria; nessun controllo kernel viene saltato.

## Stato delle build e degli audit

- Candidato integrato con tutti i `#print axioms`: PASS in 0:08.38; 213/213 rapporti standard, zero errori/warning.
- Compilazione diretta installata: PASS, 9,16 secondi, 234/234 rapporti standard, zero errori/warning, picco 7.198.784 KiB.
- `lake build Collatz`: `__LAKE_COLLA TZ_STATUS__`.
- `lake build`: PASS, 8736 job, 2,31 secondi, zero errori/warning.
- Audit installato: PASS, 234/234 rapporti in 2,60 secondi; 21/21 controlli chiave in 2,45 secondi.
- Gate statico H: PASS; manifest dei 16 chunk valido, 4093 input con 15 chunk da 256 e uno da 253.

## Memoria: limite richiesto non raggiunto

- Solo `import Mathlib`: picco misurato 6751848 KiB, già superiore a 5 GB.
- Modulo completo del candidato: picco misurato 7161832 KiB, circa 7,15 GB, compilato da solo e lontano dal limite hardware di 16 GB.
- Il gate H `release` ha quindi un'unica voce `FAIL`: `maximum RSS ... is not below 5 GB (decimal)`. Non si presenta il risultato come conforme al vincolo RSS.
- La differenza finale-baseline è soltanto descrittiva, non una misura del picco RSS attribuibile esclusivamente al certificato.

## Copertura matematica e limiti

- Identità affine e bound della correzione: [P], inclusi `k=0`, `S=0` e sottrazione naturale controllata.
- Equivalenza parola/residuo modulo `2^k`, unicità della classe e divisibilità: [P].
- Bound non-discesa e criterio di discesa: [P].
- Strict universale per `n≥3,k≥1` sotto la sola non-discesa: **OPEN**, equivalente a escludere ritorni/cicli non banali; solo le forme condizionate con crescita o non-ritorno sono dimostrate.
- Clausola del massimo a 27: **REFUTED**. Il massimo certificato è 81 a 703 e 1407; 27 ha primo calo 59 e massimizza il rapporto `59/5` soltanto secondo l'audit numerico indipendente.
- Il certificato finito vale solo per `3≤n<4096`; nessun drift globale o Collatz incondizionato è affermato.

## Tabella completa degli assiomi

Ogni riga deriva da un reale `#print axioms` sul candidato integrato. «Nessuno» indica `does not depend on any axioms`; tutte le altre dipendenze sono sottoinsiemi di `propext`, `Classical.choice`, `Quot.sound`.

<!-- AXIOM_TABLE_START -->
| # | Dichiarazione | Tipo | Riga | Assiomi |
|---:|---|---|---:|---|
| 1 | `CollatzNonDescentRigidity.acceleratedStep` | def | 26 | propext, Classical.choice, Quot.sound |
| 2 | `CollatzNonDescentRigidity.acceleratedOrbit` | def | 30 | propext, Classical.choice, Quot.sound |
| 3 | `CollatzNonDescentRigidity.acceleratedOrbit_zero` | theorem | 32 | propext, Classical.choice, Quot.sound |
| 4 | `CollatzNonDescentRigidity.acceleratedOrbit_succ` | theorem | 34 | propext, Classical.choice, Quot.sound |
| 5 | `CollatzNonDescentRigidity.cycleOdds` | def | 39 | propext, Classical.choice, Quot.sound |
| 6 | `CollatzNonDescentRigidity.cycleCorrection` | def | 44 | propext, Classical.choice, Quot.sound |
| 7 | `CollatzNonDescentRigidity.cycleOdds_zero` | theorem | 50 | propext, Classical.choice, Quot.sound |
| 8 | `CollatzNonDescentRigidity.cycleCorrection_zero` | theorem | 52 | propext, Classical.choice, Quot.sound |
| 9 | `CollatzNonDescentRigidity.cycleOdds_succ_of_even` | theorem | 54 | propext, Classical.choice, Quot.sound |
| 10 | `CollatzNonDescentRigidity.cycleOdds_succ_of_odd` | theorem | 58 | propext, Classical.choice, Quot.sound |
| 11 | `CollatzNonDescentRigidity.cycleCorrection_succ_of_even` | theorem | 62 | propext, Classical.choice, Quot.sound |
| 12 | `CollatzNonDescentRigidity.cycleCorrection_succ_of_odd` | theorem | 67 | propext, Classical.choice, Quot.sound |
| 13 | `CollatzNonDescentRigidity.two_mul_acceleratedStep_of_even` | theorem | 73 | propext, Classical.choice, Quot.sound |
| 14 | `CollatzNonDescentRigidity.two_mul_acceleratedStep_of_odd` | theorem | 80 | propext, Classical.choice, Quot.sound |
| 15 | `CollatzNonDescentRigidity.two_pow_mul_orbit_eq_three_pow_mul_add_correction` | theorem | 91 | propext, Classical.choice, Quot.sound |
| 16 | `CollatzNonDescentRigidity.cycleOdds_le` | theorem | 121 | propext, Classical.choice, Quot.sound |
| 17 | `CollatzNonDescentRigidity.cycleOdds_monotone` | theorem | 132 | propext, Classical.choice, Quot.sound |
| 18 | `CollatzNonDescentRigidity.cycleCorrection_eq_zero_of_cycleOdds_eq_zero` | theorem | 141 | propext, Classical.choice, Quot.sound |
| 19 | `CollatzNonDescentRigidity.cycleCorrection_pos_of_cycleOdds_pos` | theorem | 154 | propext, Classical.choice, Quot.sound |
| 20 | `CollatzNonDescentRigidity.cycleCorrection_pos_iff_cycleOdds_pos` | theorem | 168 | propext, Classical.choice, Quot.sound |
| 21 | `CollatzNonDescentRigidity.correctionSummand` | def | 180 | propext, Classical.choice, Quot.sound |
| 22 | `CollatzNonDescentRigidity.correctionSummand_add_one` | theorem | 186 | propext, Classical.choice, Quot.sound |
| 23 | `CollatzNonDescentRigidity.cycleCorrection_eq_sum` | theorem | 199 | propext, Classical.choice, Quot.sound |
| 24 | `CollatzNonDescentRigidity.cycleCorrection_scaled_bound` | theorem | 238 | propext, Classical.choice, Quot.sound |
| 25 | `CollatzNonDescentRigidity.cycleCorrection_add_two_pow_bound` | theorem | 268 | propext, Classical.choice, Quot.sound |
| 26 | `CollatzNonDescentRigidity.cycleCorrection_bound` | theorem | 287 | propext, Classical.choice, Quot.sound |
| 27 | `CollatzNonDescentRigidity.OddSuffix` | def | 305 | propext, Classical.choice, Quot.sound |
| 28 | `CollatzNonDescentRigidity.cycleOdds_eq_zero_of_all_even` | theorem | 310 | propext, Classical.choice, Quot.sound |
| 29 | `CollatzNonDescentRigidity.cycleCorrection_scaled_bound_eq_of_oddSuffix` | theorem | 321 | propext, Classical.choice, Quot.sound |
| 30 | `CollatzNonDescentRigidity.cycleCorrection_add_two_pow_eq_of_oddSuffix` | theorem | 356 | propext, Classical.choice, Quot.sound |
| 31 | `CollatzNonDescentRigidity.cycleCorrection_bound_eq_of_oddSuffix` | theorem | 376 | propext, Classical.choice, Quot.sound |
| 32 | `CollatzNonDescentRigidity.parityBit` | def | 413 | propext, Classical.choice, Quot.sound |
| 33 | `CollatzNonDescentRigidity.parityVector` | def | 416 | propext, Classical.choice, Quot.sound |
| 34 | `CollatzNonDescentRigidity.parityWord` | def | 419 | propext, Classical.choice, Quot.sound |
| 35 | `CollatzNonDescentRigidity.parityVector_zero` | theorem | 423 | propext, Classical.choice, Quot.sound |
| 36 | `CollatzNonDescentRigidity.parityWord_zero` | theorem | 425 | propext, Classical.choice, Quot.sound |
| 37 | `CollatzNonDescentRigidity.parityWord_length` | theorem | 428 | propext, Classical.choice, Quot.sound |
| 38 | `CollatzNonDescentRigidity.acceleratedOrbit_succ_apply` | theorem | 431 | propext, Classical.choice, Quot.sound |
| 39 | `CollatzNonDescentRigidity.acceleratedOrbit_one` | theorem | 435 | propext, Classical.choice, Quot.sound |
| 40 | `CollatzNonDescentRigidity.acceleratedOrbit_add` | theorem | 439 | propext, Classical.choice, Quot.sound |
| 41 | `CollatzNonDescentRigidity.parityVector_succ` | theorem | 444 | propext, Classical.choice, Quot.sound |
| 42 | `CollatzNonDescentRigidity.parityVector_succ'` | theorem | 448 | propext, Classical.choice, Quot.sound |
| 43 | `CollatzNonDescentRigidity.parityBit_of_odd` | theorem | 452 | propext, Classical.choice, Quot.sound |
| 44 | `CollatzNonDescentRigidity.parityBit_of_even` | theorem | 455 | propext, Classical.choice, Quot.sound |
| 45 | `CollatzNonDescentRigidity.parityBit_eq_true` | theorem | 459 | propext, Classical.choice, Quot.sound |
| 46 | `CollatzNonDescentRigidity.parityBit_eq_false` | theorem | 462 | propext, Classical.choice, Quot.sound |
| 47 | `CollatzNonDescentRigidity.parityBit_eq_decide_mod` | theorem | 465 | propext, Classical.choice, Quot.sound |
| 48 | `CollatzNonDescentRigidity.acceleratedStep_of_even` | theorem | 468 | propext, Classical.choice, Quot.sound |
| 49 | `CollatzNonDescentRigidity.acceleratedStep_of_odd` | theorem | 472 | propext, Classical.choice, Quot.sound |
| 50 | `CollatzNonDescentRigidity.parityWord_succ` | theorem | 478 | propext, Classical.choice, Quot.sound |
| 51 | `CollatzNonDescentRigidity.parityWord_succ_cons` | theorem | 484 | propext, Classical.choice, Quot.sound |
| 52 | `CollatzNonDescentRigidity.parityWord_get` | theorem | 488 | propext, Classical.choice, Quot.sound |
| 53 | `CollatzNonDescentRigidity.parityWord_eq_iff` | theorem | 494 | propext, Classical.choice, Quot.sound |
| 54 | `CollatzNonDescentRigidity.parityWord_add` | theorem | 502 | propext, Classical.choice, Quot.sound |
| 55 | `CollatzNonDescentRigidity.cycleOdds_succ` | theorem | 513 | propext, Classical.choice, Quot.sound |
| 56 | `CollatzNonDescentRigidity.cycleOdds_eq_count_true` | theorem | 518 | propext, Classical.choice, Quot.sound |
| 57 | `CollatzNonDescentRigidity.cycleOdds_add_count_false` | theorem | 530 | propext, Classical.choice, Quot.sound |
| 58 | `CollatzNonDescentRigidity.count_false_parityWord` | theorem | 537 | propext, Classical.choice, Quot.sound |
| 59 | `CollatzNonDescentRigidity.cycleOdds_add` | theorem | 542 | propext, Classical.choice, Quot.sound |
| 60 | `CollatzNonDescentRigidity.cycleOdds_succ_apply` | theorem | 547 | propext, Classical.choice, Quot.sound |
| 61 | `CollatzNonDescentRigidity.cycleOdds_pos_iff` | theorem | 553 | propext, Classical.choice, Quot.sound |
| 62 | `CollatzNonDescentRigidity.true_mem_parityWord_iff` | theorem | 578 | propext, Classical.choice, Quot.sound |
| 63 | `CollatzNonDescentRigidity.cycleOdds_eq_zero_iff` | theorem | 583 | propext, Classical.choice, Quot.sound |
| 64 | `CollatzNonDescentRigidity.acceleratedStep_pos` | theorem | 598 | propext, Classical.choice, Quot.sound |
| 65 | `CollatzNonDescentRigidity.acceleratedOrbit_pos` | theorem | 608 | propext, Classical.choice, Quot.sound |
| 66 | `CollatzNonDescentRigidity.acceleratedOrbit_add_eq_of_cycle` | theorem | 617 | propext, Classical.choice, Quot.sound |
| 67 | `CollatzNonDescentRigidity.acceleratedOrbit_add_mul_of_cycle` | theorem | 623 | propext, Classical.choice, Quot.sound |
| 68 | `CollatzNonDescentRigidity.acceleratedStep_zero` | theorem | 632 | propext, Classical.choice, Quot.sound |
| 69 | `CollatzNonDescentRigidity.acceleratedStep_one` | theorem | 635 | propext, Classical.choice, Quot.sound |
| 70 | `CollatzNonDescentRigidity.acceleratedStep_two` | theorem | 638 | propext, Classical.choice, Quot.sound |
| 71 | `CollatzNonDescentRigidity.wordNext` | def | 657 | propext |
| 72 | `CollatzNonDescentRigidity.wordData` | def | 661 | propext |
| 73 | `CollatzNonDescentRigidity.wordOdds` | def | 664 | Nessuno |
| 74 | `CollatzNonDescentRigidity.wordCorrection` | def | 667 | propext |
| 75 | `CollatzNonDescentRigidity.wordData_nil` | theorem | 669 | propext |
| 76 | `CollatzNonDescentRigidity.wordOdds_nil` | theorem | 671 | Nessuno |
| 77 | `CollatzNonDescentRigidity.wordCorrection_nil` | theorem | 673 | propext |
| 78 | `CollatzNonDescentRigidity.wordData_snoc` | theorem | 675 | propext, Quot.sound |
| 79 | `CollatzNonDescentRigidity.foldl_wordNext_fst` | theorem | 680 | propext, Quot.sound |
| 80 | `CollatzNonDescentRigidity.wordData_time` | theorem | 689 | propext, Quot.sound |
| 81 | `CollatzNonDescentRigidity.wordOdds_snoc` | theorem | 694 | propext, Classical.choice, Quot.sound |
| 82 | `CollatzNonDescentRigidity.wordCorrection_snoc` | theorem | 698 | propext, Quot.sound |
| 83 | `CollatzNonDescentRigidity.cycleOdds_eq_wordOdds` | theorem | 704 | propext, Classical.choice, Quot.sound |
| 84 | `CollatzNonDescentRigidity.cycleCorrection_eq_wordCorrection` | theorem | 709 | propext, Classical.choice, Quot.sound |
| 85 | `CollatzNonDescentRigidity.cycleOdds_eq_of_parityWord_eq` | theorem | 727 | propext, Classical.choice, Quot.sound |
| 86 | `CollatzNonDescentRigidity.cycleCorrection_eq_of_parityWord_eq` | theorem | 732 | propext, Classical.choice, Quot.sound |
| 87 | `CollatzNonDescentRigidity.cycleOdds_and_cycleCorrection_eq_of_parityWord_eq` | theorem | 738 | propext, Classical.choice, Quot.sound |
| 88 | `CollatzNonDescentRigidity.acceleratedStep_modEq_of_modEq_two_mul` | theorem | 758 | propext, Classical.choice, Quot.sound |
| 89 | `CollatzNonDescentRigidity.modEq_two_pow_succ_of_acceleratedStep_modEq` | theorem | 784 | propext, Classical.choice, Quot.sound |
| 90 | `CollatzNonDescentRigidity.parityWord_eq_of_modEq` | theorem | 815 | propext, Classical.choice, Quot.sound |
| 91 | `CollatzNonDescentRigidity.modEq_of_parityWord_eq` | theorem | 833 | propext, Classical.choice, Quot.sound |
| 92 | `CollatzNonDescentRigidity.parity_word_fixes_residue_mod_pow2` | theorem | 853 | propext, Classical.choice, Quot.sound |
| 93 | `CollatzNonDescentRigidity.parityWord_eq_iff_mod` | theorem | 858 | propext, Classical.choice, Quot.sound |
| 94 | `CollatzNonDescentRigidity.non_descent_class_uniqueness` | theorem | 863 | propext, Classical.choice, Quot.sound |
| 95 | `CollatzNonDescentRigidity.two_pow_dvd_three_pow_mul_add_correction` | theorem | 871 | propext, Classical.choice, Quot.sound |
| 96 | `CollatzNonDescentRigidity.affine_data_eq_of_parityWord_eq` | theorem | 876 | propext, Classical.choice, Quot.sound |
| 97 | `CollatzNonDescentRigidity.non_descent_class_uniqueness_and_dvd` | theorem | 883 | propext, Classical.choice, Quot.sound |
| 98 | `CollatzNonDescentRigidity.affine_mul_le_of_le` | theorem | 910 | Nessuno |
| 99 | `CollatzNonDescentRigidity.affine_tsub_mul_le` | theorem | 920 | propext |
| 100 | `CollatzNonDescentRigidity.affine_tsub_mul_le_of_le` | theorem | 927 | propext |
| 101 | `CollatzNonDescentRigidity.affine_sub_mul_le_int` | theorem | 933 | propext, Classical.choice, Quot.sound |
| 102 | `CollatzNonDescentRigidity.affine_mul_lt_iff` | theorem | 944 | propext, Classical.choice, Quot.sound |
| 103 | `CollatzNonDescentRigidity.affine_mul_eq_iff` | theorem | 951 | Nessuno |
| 104 | `CollatzNonDescentRigidity.affine_endpoint_lt_of_two_mul_le_of_correction_lt` | theorem | 963 | propext |
| 105 | `CollatzNonDescentRigidity.affine_le_add_div_iff` | theorem | 977 | propext |
| 106 | `CollatzNonDescentRigidity.nonDescent_mul_le` | theorem | 995 | propext |
| 107 | `CollatzNonDescentRigidity.nonDescent_tsub_mul_le` | theorem | 1005 | propext |
| 108 | `CollatzNonDescentRigidity.nonDescent_tsub_mul_le_of_gap` | theorem | 1013 | propext |
| 109 | `CollatzNonDescentRigidity.nonDescent_sub_mul_le_int` | theorem | 1021 | propext, Classical.choice, Quot.sound |
| 110 | `CollatzNonDescentRigidity.nonDescent_le_add_div` | theorem | 1029 | propext |
| 111 | `CollatzNonDescentRigidity.exists_iterate_lt_of_two_mul_le_of_correction_lt` | theorem | 1036 | propext, Classical.choice, Quot.sound |
| 112 | `CollatzNonDescentRigidity.iterate_add_of_fixed` | theorem | 1052 | Nessuno |
| 113 | `CollatzNonDescentRigidity.isPeriodicPt_of_fixed` | theorem | 1058 | Nessuno |
| 114 | `CollatzNonDescentRigidity.ratio_normal_form` | theorem | 1064 | propext, Classical.choice, Quot.sound |
| 115 | `CollatzNonDescentRigidity.ratio_le_iff` | theorem | 1069 | propext, Classical.choice, Quot.sound |
| 116 | `CollatzNonDescentRigidity.ratio_lt_iff` | theorem | 1074 | propext, Classical.choice, Quot.sound |
| 117 | `CollatzNonDescentRigidity.ratio_le_iff_le_of_affine` | theorem | 1079 | propext, Classical.choice, Quot.sound |
| 118 | `CollatzNonDescentRigidity.ratio_lt_iff_lt_of_affine` | theorem | 1087 | propext, Classical.choice, Quot.sound |
| 119 | `CollatzNonDescentRigidity.ratio_eq_iff_eq_of_affine` | theorem | 1096 | propext, Classical.choice, Quot.sound |
| 120 | `CollatzNonDescentRigidity.nonDescent_ratio_le` | theorem | 1110 | propext, Classical.choice, Quot.sound |
| 121 | `CollatzNonDescentRigidity.nonDescent_ratio_lt_iff` | theorem | 1124 | propext, Classical.choice, Quot.sound |
| 122 | `CollatzNonDescentRigidity.nonDescent_ratio_eq_iff` | theorem | 1140 | propext, Classical.choice, Quot.sound |
| 123 | `CollatzNonDescentRigidity.nonDescent_ratio_eq_of_fixed` | theorem | 1155 | propext, Classical.choice, Quot.sound |
| 124 | `CollatzNonDescentRigidity.NonDescentPrefix` | def | 1164 | propext, Classical.choice, Quot.sound |
| 125 | `CollatzNonDescentRigidity.nonDescent_two_pow_mul_le` | theorem | 1168 | propext, Classical.choice, Quot.sound |
| 126 | `CollatzNonDescentRigidity.nonDescent_gap_mul_le` | theorem | 1179 | propext, Classical.choice, Quot.sound |
| 127 | `CollatzNonDescentRigidity.nonDescent_gap_mul_le_int` | theorem | 1185 | propext, Classical.choice, Quot.sound |
| 128 | `CollatzNonDescentRigidity.nonDescent_le_correction_div` | theorem | 1192 | propext, Classical.choice, Quot.sound |
| 129 | `CollatzNonDescentRigidity.exists_descent_of_two_mul_le_of_correction_lt` | theorem | 1198 | propext, Classical.choice, Quot.sound |
| 130 | `CollatzNonDescentRigidity.nonDescent_correction_ratio_le` | theorem | 1212 | propext, Classical.choice, Quot.sound |
| 131 | `CollatzNonDescentRigidity.correction_ratio_lt_iff` | theorem | 1226 | propext, Classical.choice, Quot.sound |
| 132 | `CollatzNonDescentRigidity.correction_ratio_lt_of_orbit_lt` | theorem | 1241 | propext, Classical.choice, Quot.sound |
| 133 | `CollatzNonDescentRigidity.correction_ratio_lt_of_nonDescent_ne` | theorem | 1250 | propext, Classical.choice, Quot.sound |
| 134 | `CollatzNonDescentRigidity.correction_ratio_eq_iff` | theorem | 1263 | propext, Classical.choice, Quot.sound |
| 135 | `CollatzNonDescentRigidity.correction_ratio_eq_of_cycle` | theorem | 1277 | propext, Classical.choice, Quot.sound |
| 136 | `CollatzNonDescentRigidity.isPeriodicPt_acceleratedStep_of_cycle` | theorem | 1285 | propext, Classical.choice, Quot.sound |
| 137 | `CollatzNonDescentRigidity.acceleratedOrbit_add_of_cycle` | theorem | 1292 | propext, Classical.choice, Quot.sound |
| 138 | `CollatzNonDescentRigidity.EdgeCases.zero_period_edge_data` | theorem | 1314 | propext, Classical.choice, Quot.sound |
| 139 | `CollatzNonDescentRigidity.EdgeCases.strict_factored_rat_counterexample_k_zero` | theorem | 1320 | propext, Classical.choice, Quot.sound |
| 140 | `CollatzNonDescentRigidity.EdgeCases.zero_start_edge_data` | theorem | 1329 | propext, Classical.choice, Quot.sound |
| 141 | `CollatzNonDescentRigidity.EdgeCases.nonstrict_factored_rat_counterexample_n_zero` | theorem | 1335 | propext, Classical.choice, Quot.sound |
| 142 | `CollatzNonDescentRigidity.EdgeCases.trivial_cycle_edge_data` | theorem | 1345 | propext, Classical.choice, Quot.sound |
| 143 | `CollatzNonDescentRigidity.EdgeCases.trivial_cycle_nonDescent` | theorem | 1350 | propext, Classical.choice, Quot.sound |
| 144 | `CollatzNonDescentRigidity.EdgeCases.strict_factored_rat_counterexample_trivial_cycle` | theorem | 1357 | propext, Classical.choice, Quot.sound |
| 145 | `CollatzNonDescentRigidity.EdgeCases.nonstrict_factored_nat_div_counterexample` | theorem | 1364 | propext, Classical.choice, Quot.sound |
| 146 | `CollatzNonDescentRigidity.EdgeCases.nonstrict_factored_int_div_counterexample` | theorem | 1369 | propext, Classical.choice, Quot.sound |
| 147 | `CollatzNonDescentRigidity.EdgeCases.drop_criterion_needs_strict_correction` | theorem | 1376 | propext, Classical.choice, Quot.sound |
| 148 | `CollatzNonDescentRigidity.EdgeCases.odd_count_alone_does_not_characterize_bound_equality` | theorem | 1386 | propext, Classical.choice, Quot.sound |
| 149 | `CollatzNonDescentRigidity.EdgeCases.all_even_positive_time_correction_edge_data` | theorem | 1394 | propext, Classical.choice, Quot.sound |
| 150 | `CollatzNonDescentRigidity.EdgeCases.truncated_gap_sign_edge_data` | theorem | 1401 | propext, Classical.choice, Quot.sound |
| 151 | `CollatzNonDescentRigidity.Finite.descentSearch` | def | 1416 | propext, Classical.choice, Quot.sound |
| 152 | `CollatzNonDescentRigidity.Finite.firstDescent` | def | 1424 | propext, Classical.choice, Quot.sound |
| 153 | `CollatzNonDescentRigidity.Finite.orbit_zero` | theorem | 1427 | propext, Classical.choice, Quot.sound |
| 154 | `CollatzNonDescentRigidity.Finite.orbit_succ` | theorem | 1429 | propext, Classical.choice, Quot.sound |
| 155 | `CollatzNonDescentRigidity.Finite.descentSearch_some` | theorem | 1434 | propext, Classical.choice, Quot.sound |
| 156 | `CollatzNonDescentRigidity.Finite.firstDescent_some` | theorem | 1462 | propext, Classical.choice, Quot.sound |
| 157 | `CollatzNonDescentRigidity.Finite.IsFirstDescent` | def | 1471 | propext, Classical.choice, Quot.sound |
| 158 | `CollatzNonDescentRigidity.Finite.smallDescentCheck` | def | 1477 | propext, Classical.choice, Quot.sound |
| 159 | `CollatzNonDescentRigidity.Finite.smallDescentCheck_sound` | theorem | 1482 | propext, Classical.choice, Quot.sound |
| 160 | `CollatzNonDescentRigidity.Finite.descentChunkCertified` | def | 1499 | propext, Classical.choice, Quot.sound |
| 161 | `CollatzNonDescentRigidity.Finite.DescentCertified` | def | 1503 | propext, Classical.choice, Quot.sound |
| 162 | `CollatzNonDescentRigidity.Finite.descentChunkCertified_sound` | theorem | 1508 | propext, Classical.choice, Quot.sound |
| 163 | `CollatzNonDescentRigidity.Finite.descentCertified_union` | theorem | 1517 | propext, Classical.choice, Quot.sound |
| 164 | `CollatzNonDescentRigidity.Finite.descent_chunk_000` | theorem | 1527 | propext, Classical.choice, Quot.sound |
| 165 | `CollatzNonDescentRigidity.Finite.descent_chunk_001` | theorem | 1530 | propext, Classical.choice, Quot.sound |
| 166 | `CollatzNonDescentRigidity.Finite.descent_chunk_002` | theorem | 1533 | propext, Classical.choice, Quot.sound |
| 167 | `CollatzNonDescentRigidity.Finite.descent_chunk_003` | theorem | 1536 | propext, Classical.choice, Quot.sound |
| 168 | `CollatzNonDescentRigidity.Finite.descent_chunk_004` | theorem | 1539 | propext, Classical.choice, Quot.sound |
| 169 | `CollatzNonDescentRigidity.Finite.descent_chunk_005` | theorem | 1542 | propext, Classical.choice, Quot.sound |
| 170 | `CollatzNonDescentRigidity.Finite.descent_chunk_006` | theorem | 1545 | propext, Classical.choice, Quot.sound |
| 171 | `CollatzNonDescentRigidity.Finite.descent_chunk_007` | theorem | 1548 | propext, Classical.choice, Quot.sound |
| 172 | `CollatzNonDescentRigidity.Finite.descent_chunk_008` | theorem | 1551 | propext, Classical.choice, Quot.sound |
| 173 | `CollatzNonDescentRigidity.Finite.descent_chunk_009` | theorem | 1554 | propext, Classical.choice, Quot.sound |
| 174 | `CollatzNonDescentRigidity.Finite.descent_chunk_010` | theorem | 1557 | propext, Classical.choice, Quot.sound |
| 175 | `CollatzNonDescentRigidity.Finite.descent_chunk_011` | theorem | 1560 | propext, Classical.choice, Quot.sound |
| 176 | `CollatzNonDescentRigidity.Finite.descent_chunk_012` | theorem | 1563 | propext, Classical.choice, Quot.sound |
| 177 | `CollatzNonDescentRigidity.Finite.descent_chunk_013` | theorem | 1566 | propext, Classical.choice, Quot.sound |
| 178 | `CollatzNonDescentRigidity.Finite.descent_chunk_014` | theorem | 1569 | propext, Classical.choice, Quot.sound |
| 179 | `CollatzNonDescentRigidity.Finite.descent_chunk_015` | theorem | 1572 | propext, Classical.choice, Quot.sound |
| 180 | `CollatzNonDescentRigidity.Finite.firstDescent_27` | theorem | 1575 | propext, Classical.choice, Quot.sound |
| 181 | `CollatzNonDescentRigidity.Finite.isFirstDescent_27` | theorem | 1577 | propext, Classical.choice, Quot.sound |
| 182 | `CollatzNonDescentRigidity.Finite.descent_27_value` | theorem | 1581 | propext, Classical.choice, Quot.sound |
| 183 | `CollatzNonDescentRigidity.Finite.firstDescent_703` | theorem | 1584 | propext, Classical.choice, Quot.sound |
| 184 | `CollatzNonDescentRigidity.Finite.isFirstDescent_703` | theorem | 1586 | propext, Classical.choice, Quot.sound |
| 185 | `CollatzNonDescentRigidity.Finite.descent_703_value` | theorem | 1590 | propext, Classical.choice, Quot.sound |
| 186 | `CollatzNonDescentRigidity.Finite.firstDescent_1407` | theorem | 1592 | propext, Classical.choice, Quot.sound |
| 187 | `CollatzNonDescentRigidity.Finite.isFirstDescent_1407` | theorem | 1594 | propext, Classical.choice, Quot.sound |
| 188 | `CollatzNonDescentRigidity.Finite.descent_1407_value` | theorem | 1598 | propext, Classical.choice, Quot.sound |
| 189 | `CollatzNonDescentRigidity.Finite.descentCertified_3_4093` | theorem | 1602 | propext, Classical.choice, Quot.sound |
| 190 | `CollatzNonDescentRigidity.Finite.smallDescent_below_4096` | theorem | 1636 | propext, Classical.choice, Quot.sound |
| 191 | `CollatzNonDescentRigidity.Finite.exists_descent_below_4096` | theorem | 1642 | propext, Classical.choice, Quot.sound |
| 192 | `CollatzNonDescentRigidity.Finite.firstDescent_maximum_81` | theorem | 1648 | propext, Classical.choice, Quot.sound |
| 193 | `CollatzNonDescentRigidity.Finite.firstDescent_27_not_unique_maximum` | theorem | 1658 | propext, Classical.choice, Quot.sound |
| 194 | `CollatzNonDescentRigidity.Finite.trajectory_27_affine_at_first` | theorem | 1671 | propext, Classical.choice, Quot.sound |
| 195 | `CollatzNonDescentRigidity.Finite.trajectory_27_correction_bound_at_first` | theorem | 1676 | propext, Classical.choice, Quot.sound |
| 196 | `CollatzNonDescentRigidity.Finite.extremal_703_affine_at_first` | theorem | 1682 | propext, Classical.choice, Quot.sound |
| 197 | `CollatzNonDescentRigidity.Finite.extremal_703_correction_bound_at_first` | theorem | 1687 | propext, Classical.choice, Quot.sound |
| 198 | `CollatzNonDescentRigidity.Finite.extremal_1407_affine_at_first` | theorem | 1693 | propext, Classical.choice, Quot.sound |
| 199 | `CollatzNonDescentRigidity.Finite.extremal_1407_correction_bound_at_first` | theorem | 1698 | propext, Classical.choice, Quot.sound |
| 200 | `CollatzNonDescentRigidity.Finite.trajectory_27_affine_numeric` | theorem | 1711 | propext, Classical.choice, Quot.sound |
| 201 | `CollatzNonDescentRigidity.Finite.extremal_703_affine_numeric` | theorem | 1718 | propext, Classical.choice, Quot.sound |
| 202 | `CollatzNonDescentRigidity.Finite.extremal_1407_affine_numeric` | theorem | 1725 | propext, Classical.choice, Quot.sound |
| 203 | `CollatzNonDescentRigidity.FirstDescent.IsFirstDescent` | def | 1749 | Nessuno |
| 204 | `CollatzNonDescentRigidity.FirstDescent.isFirstDescent_unique` | theorem | 1753 | propext, Quot.sound |
| 205 | `CollatzNonDescentRigidity.FirstDescent.exists_isFirstDescent_iff` | theorem | 1764 | propext, Classical.choice, Quot.sound |
| 206 | `CollatzNonDescentRigidity.FirstDescent.exists_isFirstDescent_le_of_descent` | theorem | 1783 | propext, Classical.choice, Quot.sound |
| 207 | `CollatzNonDescentRigidity.FirstDescent.searchFrom` | def | 1795 | Nessuno |
| 208 | `CollatzNonDescentRigidity.FirstDescent.search` | def | 1801 | Nessuno |
| 209 | `CollatzNonDescentRigidity.FirstDescent.searchFrom_sound` | theorem | 1805 | propext, Quot.sound |
| 210 | `CollatzNonDescentRigidity.FirstDescent.searchFrom_complete` | theorem | 1827 | propext, Classical.choice, Quot.sound |
| 211 | `CollatzNonDescentRigidity.FirstDescent.search_sound` | theorem | 1848 | propext, Quot.sound |
| 212 | `CollatzNonDescentRigidity.FirstDescent.search_complete` | theorem | 1857 | propext, Classical.choice, Quot.sound |
| 213 | `CollatzNonDescentRigidity.FirstDescent.search_exists_some_iff` | theorem | 1864 | propext, Classical.choice, Quot.sound |
| 214 | `CollatzNonDescentRigidity.FirstDescent.search_eq_none_iff` | theorem | 1874 | propext, Classical.choice, Quot.sound |
| 215 | `CollatzNonDescentRigidity.FirstDescent.search_some_eq_of_isFirstDescent` | theorem | 1890 | propext, Quot.sound |
| 216 | `CollatzNonDescentRigidity.FirstDescent.IsFirstAcceleratedDescent` | abbrev | 1910 | propext, Classical.choice, Quot.sound |
| 217 | `CollatzNonDescentRigidity.FirstDescent.firstAcceleratedDescent` | abbrev | 1914 | propext, Classical.choice, Quot.sound |
| 218 | `CollatzNonDescentRigidity.FirstDescent.isFirstAcceleratedDescent_iff` | theorem | 1918 | propext, Classical.choice, Quot.sound |
| 219 | `CollatzNonDescentRigidity.FirstDescent.isFirstAcceleratedDescent_unique` | theorem | 1924 | propext, Classical.choice, Quot.sound |
| 220 | `CollatzNonDescentRigidity.FirstDescent.firstAcceleratedDescent_sound` | theorem | 1929 | propext, Classical.choice, Quot.sound |
| 221 | `CollatzNonDescentRigidity.FirstDescent.firstAcceleratedDescent_exists_some_iff` | theorem | 1935 | propext, Classical.choice, Quot.sound |
| 222 | `CollatzNonDescentRigidity.FirstDescent.firstAcceleratedDescent_eq_none_iff` | theorem | 1941 | propext, Classical.choice, Quot.sound |
| 223 | `CollatzNonDescentRigidity.FirstDescent.firstAcceleratedDescent_some_eq_of_isFirst` | theorem | 1947 | propext, Classical.choice, Quot.sound |
| 224 | `CollatzNonDescentRigidity.Release.n27_not_maximum_of_dropTime` | theorem | 1969 | propext, Quot.sound |
| 225 | `CollatzNonDescentRigidity.Release.n27_not_unique_maximum_of_dropTime` | theorem | 1980 | propext, Quot.sound |
| 226 | `CollatzNonDescentRigidity.Release.accelerated_nonDescent_mul_le` | theorem | 1991 | propext, Classical.choice, Quot.sound |
| 227 | `CollatzNonDescentRigidity.Release.accelerated_nonDescent_tsub_mul_le_of_gap` | theorem | 2003 | propext, Classical.choice, Quot.sound |
| 228 | `CollatzNonDescentRigidity.Release.accelerated_nonDescent_sub_mul_le_int` | theorem | 2016 | propext, Classical.choice, Quot.sound |
| 229 | `CollatzNonDescentRigidity.Release.accelerated_nonDescent_le_add_div` | theorem | 2029 | propext, Classical.choice, Quot.sound |
| 230 | `CollatzNonDescentRigidity.Release.accelerated_exists_descent_of_two_mul_le_of_correction_lt` | theorem | 2041 | propext, Classical.choice, Quot.sound |
| 231 | `CollatzNonDescentRigidity.Release.accelerated_nonDescent_ratio_le` | theorem | 2055 | propext, Classical.choice, Quot.sound |
| 232 | `CollatzNonDescentRigidity.Release.accelerated_ratio_lt_iff` | theorem | 2070 | propext, Classical.choice, Quot.sound |
| 233 | `CollatzNonDescentRigidity.Release.accelerated_ratio_eq_iff` | theorem | 2083 | propext, Classical.choice, Quot.sound |
| 234 | `CollatzNonDescentRigidity.Release.accelerated_isPeriodicPt_of_orbit_eq` | theorem | 2096 | propext, Classical.choice, Quot.sound |
<!-- AXIOM_TABLE_END -->
