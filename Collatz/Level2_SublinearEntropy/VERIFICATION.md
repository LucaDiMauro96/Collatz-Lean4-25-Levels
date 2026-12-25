# Verifica ZFC — CollatzSublinearEntropy

Comando eseguito dalla radice del progetto:

```bash
python3 Collatz/Level2_SublinearEntropy/verify.py
```

Esito: **Lean 4.33.1, exit 0; 0 errori; 0 warning; 156/156
report di `#print axioms`; nessun `sorry`, `admit`, `native_decide`, `opaque` o
assioma custom.** Gli unici assiomi presenti sono `propext`,
`Classical.choice`, `Quot.sound` (o un loro sottoinsieme). La tabella
riproduce l'output effettivo. Il log integrale è `checks/build.log`.

[P] indica un teorema o una costruzione effettivamente elaborata da Lean.
Le premesse su `thetaKorec < theta < 1` e su `k ≥ k₀` sono parte degli
enunciati dimostrati, non assiomi aggiunti. Non ci sono dichiarazioni [H]
nel modulo: la rigidità puntuale/diofantea appartiene al Livello 3 e non viene
asserita qui.

## Tutti i teoremi e lemmi pubblici

| Dichiarazione | Stato | Output effettivo di `#print axioms` (senza il nome ripetuto) |
|---|---|---|
| `entropyGap_pos_of_ne_half` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `entropyGap_pos_of_lt_half` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `binEntropy_le_of_le_of_le_half` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `binEntropy_le_of_ge_of_half_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `choose_mul_pow_mul_one_sub_pow_le_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `choose_le_exp_mul_binEntropy` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `choose_le_exp_lower` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `choose_le_exp_upper` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `mem_lowerTail` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `mem_upperTail` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `lowerTail_card_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `upperTail_card_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `sum_lowerTail_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `sum_upperTail_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `two_pow_eq_exp_mul_log_two` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `normalized_lowerTail_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `normalized_upperTail_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tendsto_succ_mul_exp_neg_mul` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tendsto_normalized_lowerTail` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tendsto_normalized_upperTail` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `sum_choose_upperHalf_odd` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `upperTail_half_odd` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `normalized_upperTail_half_odd` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `half_le_normalized_upperTail_of_lt_half` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `exists_normalized_upperTail_exp_violation` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `not_normalized_upperTail_exp_bound_of_lt_half` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddCount_zero` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddCount_succ` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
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
| `prefix_eq_of_support_eq` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddCount_eq_card_prefixSupport` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_range_oddCount_eq` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `parityPrefix_add_two_pow` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddCount_add_two_pow` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `dyadicBlock_eq_image` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_dyadicBlock` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_dyadicBlock_oddCount_eq` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_zmod_oddCount_eq` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddCount_le_length` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_dyadicBlock_oddCount_lt` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_dyadicBlock_le_oddCount` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `realLowerOddTail_eq_ceil` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `realUpperOddTail_eq_ceil` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_realLowerOddTail` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_realUpperOddTail` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `realUpperOddTail_fraction` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_Ico_two_pow_oddCount_eq` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_dyadicBlock_oddCount_zero` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_dyadicBlock_oddCount_self` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_dyadicBlock_oddCount_eq_zero_of_lt` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `binaryShannonEntropy_eq_binEntropy` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `binaryShannonEntropy_nonneg` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `binaryShannonEntropy_le_logTwo` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `binaryShannonEntropy_half` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `choose_le_exp_mul_binaryShannonEntropy` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `sum_upperTail_le_binaryShannonEntropy` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `binaryEntropyGap_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedOrbit_zero` | [P] | `does not depend on any axioms` |
| `acceleratedOrbit_succ` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `T_two_mul_add` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `T_iterate_affine` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `oddCountRecursive_add_two_pow_mul` | [P] | `depends on axioms: [propext, Quot.sound]` |
| `two_pow_mul_T_iterate_add_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `T_iterate_lt_three_pow` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `sum_pow_oddCountRecursive` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_two_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_three_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `thetaKorec_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `thetaKorec_lt_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `beta_gt_half` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `theta_pos_of_korec_lt` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `beta_thetaKorec` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cTheta_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cTheta_lt_half` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `cTheta_mem_Ioo` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `exists_tilt` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_badRes_mul_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `iterate_lt_rpow_of_good` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_dyadicBox` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badBlockFraction_eq_card_div_card` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badBlockFraction_nonneg` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badBlockFraction_le_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badBlockFraction_zero` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `mem_badRes_of_mem_badBlock` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badBlock_subset_image` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_badBlock_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `one_lt_tilt` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tilt_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tilt_estimate` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `decayRatio_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `decayRatio_lt_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badBlockFraction_le_tilt` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `chernoffDelta0_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korecDelta_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tilt_le_korecK0` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `exp_neg_chernoffDelta0` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badBlockFraction_le_exp` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badBlockFraction_le_chernoff_exp_of_k0_le` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korec_box_quantitative` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korec_dyadic_exp` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `boxQuantBadDyadic` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tendsto_korec_majorant` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tendsto_badBlockFraction` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `boxAsBadDyadic` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_goodBlock_add_badBlock` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `goodBlockFraction_eq_one_sub` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `mem_goodBlock_iff` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tendsto_goodBlockFraction` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korec_dyadic_density_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedStep_cast_even` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `acceleratedStep_cast_odd` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_acceleratedStep_even` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_acceleratedStep_sub_log_le_sublinear` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `log_acceleratedOrbit_sub_log_le_sublinear` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `oddCountRecursive_eq_oddCount` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `beta_lt_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `half_lt_korecEntropyC` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korecEntropyC_lt_beta` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korecEntropyC_lt_one` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korecEntropyGap_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korecEntropyK0_pos` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `one_div_le_beta_sub_korecEntropyC` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korecEntropyC_mul_lt_oddCountRecursive` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `card_badBlock_le_realUpperOddTail` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `sum_realUpperOddTail_eq_upperTail` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badBlockFraction_le_entropyGap_exp` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korecEntropyGap_eq_binaryEntropyGap` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `badBlockFraction_le_requestedEntropyGap_exp` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korec_dyadic_entropy_exp` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `exists_korecEntropyDecay` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `goodBlock_eq_filter` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `exists_boxQuantDyadic_korec` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `boxAsDyadicFamily_korec` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `boxAsDyadic_korec` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `tilt` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korecDelta` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korecK0` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `korecEntropyK0` | [P] | `depends on axioms: [propext, Classical.choice, Quot.sound]` |
