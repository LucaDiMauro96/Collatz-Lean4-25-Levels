# Verifica ZFC — CollatzDeltaErgodic

Comando eseguito dalla radice del progetto:

```bash
python3 Collatz/Level1_TerrasDensity/verify.py
```

Esito: **Lean 4.33.1, exit 0; 0 errori; 0 warning; 160/160
report di `#print axioms`; nessun `sorry`, `admit`, `native_decide` o assioma custom.**
Gli unici assiomi presenti sono `propext`, `Classical.choice`, `Quot.sound`
(o un loro sottoinsieme). La tabella riproduce l'output effettivo, non soltanto
quello atteso. Il log integrale è `checks/build.log`.

## Interfaccia aperta, non dimostrata

| Nome | Stato | Significato / output |
|---|---|---|
| `lyapunov_descent_of_cesaro_lt_threshold` | [H] | **Non dichiarato come teorema.** La stima logaritmica dà il coefficient stopping time; la discesa effettiva richiede un passaggio ulteriore. Nessun output `#print axioms`, perché non si asserisce l'enunciato. |
| `DiophantineFinitePrefixRigidity` | [H] | Struttura che esprime l'ipotesi di rigidità del Livello 4; non è un teorema. |
| `LyapunovDescentHypothesis` | [H] | Ipotesi esplicita che converte la bassa frequenza di Cesàro in discesa effettiva; non è dimostrata. |
| `collatz_bounded_of_diophantine_rigidity` | [H] | Non disponibile dalla sola rigidità: serve anche `LyapunovDescentHypothesis`. |
| `collatz_bounded_of_diophantine_rigidity_and_descent` | [P, condizionale] | Dimostrato con entrambe le ipotesi esplicite; i suoi assiomi logici sono soltanto quelli standard riportati sotto. |

[P] significa enunciato/costruzione effettivamente elaborata da Lean senza
ipotesi nascoste. Un teorema condizionale è [P] come implicazione, ma le sue
premesse [H] non vengono affermate.

## Tutti i teoremi e lemmi pubblici

| Dichiarazione | Stato | Output effettivo di `#print axioms` (senza il nome ripetuto) |
|---|---|---|
| `oddBit_eq_true` | [P] | `depends on axioms: [propext]` |
| `oddBit_zero` | [P] | `does not depend on any axioms` |
| `oddBit_one` | [P] | `does not depend on any axioms` |
| `collatzStep_of_even` | [P] | `depends on axioms: [propext]` |
| `collatzStep_of_odd` | [P] | `depends on axioms: [propext]` |
| `acceleratedStep_of_even` | [P] | `depends on axioms: [propext]` |
| `acceleratedStep_of_odd` | [P] | `depends on axioms: [propext]` |
| `collatzStep_eq_acceleratedStep_of_even` | [P] | `depends on axioms: [propext]` |
| `collatzStep_eq_two_mul_acceleratedStep_of_odd` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `collatzStep_collatzStep_of_odd` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `collatzStep_pos` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedStep_pos` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedStep_le_two_mul` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedOrbit_zero` | [P] | `does not depend on any axioms` |
| `acceleratedOrbit_succ` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedOrbit_succ'` | [P] | `does not depend on any axioms` |
| `acceleratedOrbit_add` | [P] | `does not depend on any axioms` |
| `acceleratedOrbit_pos` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `shift_parityVector` | [P] | `depends on axioms: [Quot.sound]` |
| `oddCount_zero` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddCount_succ` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddCount_le_length` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cesaroMean_zero` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cesaroMean_nonneg` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cesaroMean_le_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_two_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_three_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `thetaCrit_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `thetaCrit_lt_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `thetaCrit_mem_Ioo` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `three_rpow_thetaCrit` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `half_lt_thetaCrit` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `collatzStep_one` | [P] | `depends on axioms: [propext]` |
| `collatzStep_four` | [P] | `depends on axioms: [propext]` |
| `collatzStep_two` | [P] | `depends on axioms: [propext]` |
| `acceleratedStep_one` | [P] | `depends on axioms: [propext]` |
| `acceleratedStep_two` | [P] | `depends on axioms: [propext]` |
| `acceleratedOrbit_one_add_two` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedOrbit_one_le_two` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `exists_prefix_bound` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `orbitBounded_of_reachesOne` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `reachesOne_one` | [P] | `does not depend on any axioms` |
| `reachesOne_two` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `reachesOne_four` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `orbitBounded_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `orbitBounded_two` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `orbitBounded_four` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddBit_eq_decide` | [P] | `does not depend on any axioms` |
| `parityPrefix_zero` | [P] | `depends on axioms: [Quot.sound]` |
| `parityPrefix_apply_zero` | [P] | `depends on axioms: [propext]` |
| `parityPrefix_apply_succ` | [P] | `depends on axioms: [propext]` |
| `parityPrefix_succ` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedStep_modEq_of_modEq_two_mul` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `modEq_two_pow_succ_of_acceleratedStep_modEq` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `parityPrefix_mod` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `parityPrefix_eq_of_modEq` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `parityPrefix_fin_injective` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `parityPrefix_eq_iff_modEq` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `parityPrefix_fin_bijective` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `parityPrefixFinEquiv_apply` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `exists_unique_parityPrefix` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `zmodPrefix_natCast` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `zmodPrefix_injective` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `zmodPrefix_bijective` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `parityPrefixZModEquiv_apply` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `zmodPrefix_eq_iff` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_range_parityPrefix_eq` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `uniform_parityPrefix_probability` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedStep_zero` | [P] | `depends on axioms: [propext]` |
| `acceleratedStep_one_le` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedStep_iterate_pos` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedStep_iterate_one_le` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedStep_cast_even` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedStep_cast_odd` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedStep_even` | [P] | `depends on axioms: [propext]` |
| `acceleratedStep_odd` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedStep_odd_le_two_mul` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `acceleratedStep_cast_eq_factor` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedStep_iterate_eq_factorProduct` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_acceleratedStep_even` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_acceleratedStep_sub_log_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_acceleratedStep_sub_log_le_two` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddCountLyapunov_cast` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddCorrectionSum_le_correctionSum` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `correctionSum_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_iterate_sub_log_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_iterate_sub_log_le_cesaro` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_iterate_sub_log_le_coarse` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedStep_iterate_lt_of_oddCountLyapunov_le_of_negative_coarse_slope` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_iterate_le_two_count` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedStep_iterate_lt_of_two_oddCountLyapunov_lt` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedStep_iterate_le_of_two_oddCountLyapunov_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `exists_acceleratedStep_iterate_lt_of_eventually_oddCountLyapunov_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tendsto_prefixAverage_of_periodic` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `classical_orbit_one_periodic` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `accelerated_orbit_one_periodic` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `trivial_cycle_cesaro_frequency` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `accelerated_trivial_cycle_cesaro_frequency` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `accelerated_frequency_ne_classical` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `not_accelerated_trivial_cycle_frequency_one_third` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `one_third_lt_log_two_div_log_three` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `bounded_natSequence_of_periodic` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `boundedOrbit_of_descent` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `accelerated_orbit_one_bounded` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `collatz_bounded_of_descent` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `fairCoin_apply_singleton` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `fairCoin_integral_bitValue` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cylinder_eq_pi` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `measurableSet_cylinder` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `bernMeasure_cylinder` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_prefix_fiber_eq_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `finitePrefix_fraction_eq_cylinder` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `rangePrefix_fraction_eq_cylinder_of_card` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `measurePreserving_shift` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `measurable_bitValue` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `measurable_coordinateIndicator` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `integrable_coordinateIndicator` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `identDistrib_eval` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `identDistrib_coordinateIndicator` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `iIndepFun_coordinates` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `iIndepFun_coordinateIndicator` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `integral_coordinateIndicator_zero` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `ae_tendsto_coordinate_average` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `shift_preimage_cylinder` | [P] | `does not depend on any axioms` |
| `bernMeasure_shift_preimage_cylinder` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `shift_iterate_apply` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `coordinateIndicator_eq_orbit` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `birkhoffAverage_eq_coordinate_average` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `ae_tendsto_birkhoffAverage` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_acceleratedStep_sub_log_le_seven` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_orbit_sub_log_le_seven` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `eleven_twentieth_log_neg` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `high_average_of_noEarlyDescent` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `wordOddSum_parityPrefix` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `symbolicAverage_eq_wordOddSum` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `mem_highWords` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `symbolicHigh_eq_preimage` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `preimage_wordPrefix_singleton` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `measureReal_cylinder` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `measureReal_symbolicHigh` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `measurable_symbolicAverage` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `measurableSet_symbolicHigh` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tendsto_measureReal_symbolicHigh` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_range_filter_highWords` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badResidues_subset_high` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_badResidues_le_highWords` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badRatio_le_measureReal_symbolicHigh` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tendsto_badRatio` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badFraction_le_two_badRatio` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tendsto_badFraction` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `terras_density` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddCountLyapunov_eq_oddCount` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedOrbit_eq_eulerProduct` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_acceleratedOrbit_sub_log_le_cesaro` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedOrbit_lt_of_two_oddCount_lt` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `parityPrefix_fraction_eq_cylinder` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `collatz_bounded_of_diophantine_rigidity_and_descent` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `collatz_reachesOne_of_diophantine_rigidity_and_descent` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `parityPrefixFinEquiv` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `parityPrefixZModEquiv` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
