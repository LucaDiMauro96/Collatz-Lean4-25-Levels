import Collatz.Level25_GaussFiniteSupportClosure.CollatzGaussClosure

set_option warningAsError true

#check CollatzGaussClosure.acceleratedStep
#check CollatzGaussClosure.acceleratedOrbit
#check CollatzGaussClosure.cycleOdds
#check CollatzGaussClosure.cycleCorrection
#check CollatzGaussClosure.parityWord
#check CollatzGaussClosure.wordCorrection
#check CollatzGaussClosure.gaussCanonicalResidue
#check CollatzGaussClosure.IsRebelWord
#check CollatzGaussClosure.IsMinimalCounterexample
#check CollatzGaussClosure.FiniteSupportNonTrapping
#check CollatzGaussClosure.NoCompensatedDropWindow
#check CollatzGaussClosure.DefinitiveRebelBranch
#check CollatzGaussClosure.CompensatedOscillatingBranch
#check CollatzGaussClosure.three_pow_two_pow_sub_two_modEq
#check CollatzGaussClosure.three_pow_two_pow_sub_three_modEq
#check CollatzGaussClosure.three_pow_critical_not_modEq_three
#check CollatzGaussClosure.three_pow_inj_mod_pow2
#check CollatzGaussClosure.three_pow_inj_mod_pow2_mod
#check CollatzGaussClosure.three_pow_maximal_order_mod_pow2
#check CollatzGaussClosure.three_pow_critical_not_modEq_one
#check CollatzGaussClosure.gaussCanonicalResidue_snoc_false
#check CollatzGaussClosure.gaussCanonicalResidue_snoc_true_congr
#check CollatzGaussClosure.gaussCanonicalResidue_snoc_true_eq_self_iff
#check CollatzGaussClosure.gaussCanonicalResidue_snoc_update
#check CollatzGaussClosure.gaussCanonicalResidue_replicate_true
#check CollatzGaussClosure.gaussCanonicalResidue_replicate_true_ge_two_pow
#check CollatzGaussClosure.uniform_all_true_escape_for_any_L
#check CollatzGaussClosure.uniform_euler_drop_criterion
#check CollatzGaussClosure.minimalCounterexample_euler_contradiction
#check CollatzGaussClosure.uniform_large_n_compensation_band
#check CollatzGaussClosure.uniform_large_n_compensation_band_even_tail
#check CollatzGaussClosure.collatz_master_theorem_24
#check CollatzGaussClosure.tower24_reachesOne_of_pos_of_le_4096
#check CollatzGaussClosure.tower24_minimalCounterexample_range_and_size
#check CollatzGaussClosure.reachesOneWithin24_150_of_pos_of_le_4096
#check CollatzGaussClosure.no_minimalCounterexample_24
#check CollatzGaussClosure.acceleratedOrbit_two_pow_add_sub_one
#check CollatzGaussClosure.uniform_acceleratedOrbit_two_pow_sub_one
#check CollatzGaussClosure.parityWord_two_pow_sub_one
#check CollatzGaussClosure.odd_three_pow_mul_two_pow_succ_sub_one
#check CollatzGaussClosure.nonCompensationCritical
#check CollatzGaussClosure.wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le
#check CollatzGaussClosure.maxWordMetrics_12
#check CollatzGaussClosure.wordCorrection_snoc
#check CollatzGaussClosure.audit_critical_formula_k3_false
#check CollatzGaussClosure.audit_full_order_factor_same_modulus_k4_false
#check CollatzGaussClosure.audit_shifted_critical_factor_k3
#check CollatzGaussClosure.audit_gauss_true_false_residue
#check CollatzGaussClosure.audit_gauss_true_false_snoc_false
#check CollatzGaussClosure.audit_gauss_true_false_snoc_true
#check CollatzGaussClosure.audit_all_true_residue_k3
#check CollatzGaussClosure.audit_all_true_escape_weakening_k_eq_L
#check CollatzGaussClosure.audit_euler_band_requires_nonDrop
#check CollatzGaussClosure.audit_even_tail_band_requires_nonDrop
#check CollatzGaussClosure.three_pow_coprime_two_pow

#check (CollatzGaussClosure.parityVector_add : _)
#check (CollatzGaussClosure.gaussCanonicalResidue_append_eq_self_iff : _)
#check (CollatzGaussClosure.gaussCanonicalResidue_append_eq_iff : _)
#check (CollatzGaussClosure.level25_size_eq_of_shell : _)
#check (CollatzGaussClosure.level25_size_eq_iff_shell : _)
#check (CollatzGaussClosure.level25_size_ne_iff_not_shell : _)
#check (CollatzGaussClosure.level25_le_of_dvd : _)
#check (CollatzGaussClosure.level25_not_dvd_of_pos_of_lt : _)
#check (CollatzGaussClosure.level25_two_pow_le_of_dvd_add_one : _)
#check (CollatzGaussClosure.level25_eq_of_dvd_of_le : _)
#check (CollatzGaussClosure.level25_not_two_pow_dvd_add_one_of_lt : _)
#check (CollatzGaussClosure.level25_int_not_dvd_of_pos_of_lt : _)
#check (CollatzGaussClosure.level25_int_affine_of_nat : _)
#check (CollatzGaussClosure.level25_affine_identity_int : _)
#check (CollatzGaussClosure.level25_correctionCap_cast : _)
#check (CollatzGaussClosure.level25_affineGap_cast : _)
#check (CollatzGaussClosure.level25_two_pow_sub_mul : _)
#check (CollatzGaussClosure.level25_audit_shell_equivalence_needs_positive_L : _)
#check (CollatzGaussClosure.level25_audit_shell_needs_lower_bound : _)
#check (CollatzGaussClosure.level25_audit_shell_needs_upper_bound : _)
#check (CollatzGaussClosure.level25_audit_divisor_bound_needs_positive_dividend : _)
#check (CollatzGaussClosure.level25_audit_power_bound_must_be_strict : _)
#check (CollatzGaussClosure.gaussCanonicalResidue_parityWord_mod : _)
#check (CollatzGaussClosure.parityWord_eq_parityWord_iff_modEq : _)
#check (CollatzGaussClosure.parityWord_injective_of_lt_two_pow : _)
#check (CollatzGaussClosure.parityWord_eq_iff_modEq_gaussCanonicalResidue : _)
#check (CollatzGaussClosure.parityWord_add : _)
#check (CollatzGaussClosure.parityWord_double_iff_modEq_orbit : _)
#check (CollatzGaussClosure.acceleratedOrbit_eq_of_parityWord : _)
#check (CollatzGaussClosure.parityWord_zero_three : _)
#check (CollatzGaussClosure.parityWord_eight_three : _)
#check (CollatzGaussClosure.gaussCanonicalResidue_parityWord_eight_three : _)
#check (CollatzGaussClosure.parityWord_unbounded_injectivity_counterexample : _)
#check (CollatzGaussClosure.not_gaussCanonicalResidue_parityWord_eq_self_unbounded : _)
#check (CollatzGaussClosure.parityWord_add_25 : _)
#check (CollatzGaussClosure.cycleCorrection_add_two_pow_le_three_pow_25 : _)
#check (CollatzGaussClosure.two_pow_dvd_add_one_of_parityWord_eq_replicate_true_25 : _)
#check (CollatzGaussClosure.two_pow_mul_orbit_add_one_le_25 : _)
#check (CollatzGaussClosure.not_lt_two_pow_of_parityWord_append_replicate_true_25 : _)
#check (CollatzGaussClosure.two_pow_le_gaussCanonicalResidue_append_replicate_true_25 : _)
#check (CollatzGaussClosure.gaussCanonicalResidue_append_replicate_true_size_ne_strong_25 : _)
#check (CollatzGaussClosure.gaussCanonicalResidue_append_replicate_true_size_ne_25 : _)
#check (CollatzGaussClosure.gaussCanonicalResidue_append_replicate_true_not_mem_shell_25 : _)
#check (CollatzGaussClosure.audit_suffix_escape_weakening_k0_zero_L2_25 : _)
#check (CollatzGaussClosure.periodicBlockRepeat : _)
#check (CollatzGaussClosure.periodicPrefix : _)
#check (CollatzGaussClosure.foldl_wordNext_snd_periodic : _)
#check (CollatzGaussClosure.wordCorrection_append_periodic : _)
#check (CollatzGaussClosure.periodicBlockRepeat_nil : _)
#check (CollatzGaussClosure.periodicBlockRepeat_succ : _)
#check (CollatzGaussClosure.periodicBlockRepeat_length : _)
#check (CollatzGaussClosure.periodicBlockRepeat_count : _)
#check (CollatzGaussClosure.periodicBlockRepeat_correction_add : _)
#check (CollatzGaussClosure.periodicBlockRepeat_append_residue_dvd : _)
#check (CollatzGaussClosure.periodicPrefix_length : _)
#check (CollatzGaussClosure.periodicPrefix_residue_dvd : _)
#check (CollatzGaussClosure.periodicPrefix_residue_eq_bound : _)
#check (CollatzGaussClosure.periodicPrefix_residue_add_eq : _)
#check (CollatzGaussClosure.periodicPrefix_residue_eq_inj : _)
#check (CollatzGaussClosure.periodicPrefix_shell_escape : _)
#check (CollatzGaussClosure.periodicPrefix_mem_own_shell : _)
#check (CollatzGaussClosure.periodicPrefix_size : _)
#check (CollatzGaussClosure.periodicBlockRepeat_isRebel : _)
#check (CollatzGaussClosure.periodicPrefixData_TT : _)
#check (CollatzGaussClosure.periodicPrefixData_TTF : _)
#check (CollatzGaussClosure.periodicPrefixData_TFT : _)
#check (CollatzGaussClosure.periodicPrefixData_FTT : _)
#check (CollatzGaussClosure.periodicPrefix_TT_residue_dvd : _)
#check (CollatzGaussClosure.periodicPrefix_TTF_residue_dvd : _)
#check (CollatzGaussClosure.periodicPrefix_TFT_residue_dvd : _)
#check (CollatzGaussClosure.periodicPrefix_FTT_residue_dvd : _)
#check (CollatzGaussClosure.periodicPrefix_TT_add_one : _)
#check (CollatzGaussClosure.periodicPrefix_TTF_add_five : _)
#check (CollatzGaussClosure.periodicPrefix_TFT_add_seven : _)
#check (CollatzGaussClosure.periodicPrefix_FTT_add_ten : _)
#check (CollatzGaussClosure.periodicPrefix_TT_shell_escape : _)
#check (CollatzGaussClosure.periodicPrefix_TTF_shell_escape : _)
#check (CollatzGaussClosure.periodicPrefix_TFT_shell_escape : _)
#check (CollatzGaussClosure.periodicPrefix_FTT_shell_escape : _)
#check (CollatzGaussClosure.periodicPrefix_TT_size : _)
#check (CollatzGaussClosure.periodicPrefix_TTF_size : _)
#check (CollatzGaussClosure.periodicPrefix_TFT_size : _)
#check (CollatzGaussClosure.periodicPrefix_FTT_size : _)
#check (CollatzGaussClosure.periodicBlockRepeat_TT_isRebel : _)
#check (CollatzGaussClosure.periodicBlockRepeat_TTF_isRebel : _)
#check (CollatzGaussClosure.periodicBlockRepeat_TFT_isRebel : _)
#check (CollatzGaussClosure.periodicBlockRepeat_FTT_isRebel : _)
#check (CollatzGaussClosure.periodic_residue_eq_of_add_eq : _)
#check (CollatzGaussClosure.audit_periodic_TTF_k0 : _)
#check (CollatzGaussClosure.audit_periodic_TTF_k1 : _)
#check (CollatzGaussClosure.audit_periodic_TTF_k2 : _)
#check (CollatzGaussClosure.audit_periodic_TFT_k0 : _)
#check (CollatzGaussClosure.audit_periodic_TFT_k1 : _)
#check (CollatzGaussClosure.audit_periodic_TFT_k2 : _)
#check (CollatzGaussClosure.audit_periodic_FTT_k0 : _)
#check (CollatzGaussClosure.audit_periodic_FTT_k1 : _)
#check (CollatzGaussClosure.audit_periodic_FTT_k2 : _)
#check (CollatzGaussClosure.audit_periodic_FTT_k3 : _)
#check (CollatzGaussClosure.audit_periodic_TT_residues_through_12 : _)
#check (CollatzGaussClosure.audit_periodic_TTF_residues_through_12 : _)
#check (CollatzGaussClosure.audit_periodic_TFT_residues_through_12 : _)
#check (CollatzGaussClosure.audit_periodic_FTT_residues_through_12 : _)
#check (CollatzGaussClosure.audit_periodic_TTF_exact_formula_k2_false : _)
#check (CollatzGaussClosure.audit_periodic_TFT_exact_formula_k2_false : _)
#check (CollatzGaussClosure.audit_periodic_FTT_exact_formula_k3_false : _)
#check (CollatzGaussClosure.audit_periodic_TTF_size_k3_is_two : _)
#check (CollatzGaussClosure.audit_periodic_TFT_size_k3_is_one : _)
#check (CollatzGaussClosure.audit_periodic_FTT_size_k4_is_three : _)
#check (CollatzGaussClosure.audit_periodic_TT_shell_at_length_eq_L : _)
#check (CollatzGaussClosure.audit_periodic_TFT_prefix_k2_not_rebel : _)
#check (CollatzGaussClosure.audit_periodic_FTT_prefix_k1_not_rebel : _)
#check (CollatzGaussClosure.audit_periodic_FTT_prefix_k2_not_rebel : _)
#check (CollatzGaussClosure.audit_general_prefix_coherence_counterexample_m8 : _)
#check (CollatzGaussClosure.audit_uncano_nical_N_counterexample_m8 : _)
#check (CollatzGaussClosure.audit_suffix_route_prefix_not_stationary_m8 : _)
#check (CollatzGaussClosure.audit_suffix_sharp_cutoff_m8 : _)
#check (CollatzGaussClosure.audit_periodic_TFT_prefix_not_rebel_m8 : _)
#check (CollatzGaussClosure.audit_periodic_FTT_prefixes_not_rebel_m8 : _)
#check (CollatzGaussClosure.audit_periodic_TTF_blocks_through_twelve_m8 : _)
#check (CollatzGaussClosure.audit_periodic_TFT_blocks_through_twelve_m8 : _)
#check (CollatzGaussClosure.audit_periodic_FTT_blocks_through_twelve_m8 : _)
#check (CollatzGaussClosure.cycleOdds_add : _)
#check (CollatzGaussClosure.acceleratedOrbit_one_two_mul : _)
#check (CollatzGaussClosure.acceleratedOrbit_one_two_mul_add_one : _)
#check (CollatzGaussClosure.cycleOdds_one_two_mul : _)
#check (CollatzGaussClosure.cycleOdds_one_two_mul_add_one : _)
#check (CollatzGaussClosure.cycleOdds_one_le_div_add_one : _)
#check (CollatzGaussClosure.three_pow_151_add_lt_two_pow_two_mul : _)
#check (CollatzGaussClosure.nonrebel_growth_of_reachesOneWithin_150 : _)
#check (CollatzGaussClosure.rebel_growth_contradiction : _)
#check (CollatzGaussClosure.FiniteSupportNonTrappingDynamic : _)
#check (CollatzGaussClosure.finiteSupportNonTrappingDynamic_of_nonTrapping : _)
#check (CollatzGaussClosure.finiteSupportNonTrapping_of_dynamic : _)
#check (CollatzGaussClosure.finiteSupportNonTrapping_iff_dynamic : _)
#check (CollatzGaussClosure.collatz_master_theorem_25_of_dynamic : _)
#check (CollatzGaussClosure.no_minimalCounterexample_25_of_dynamic : _)
#check (CollatzGaussClosure.uniform_suffix_all_true_escape : _)
#check (CollatzGaussClosure.periodic_rebel_word_escape_p2_p3 : _)
#check (CollatzGaussClosure.finiteSupportNonTrapping_iff_no_rebel_orbit : _)
#check (CollatzGaussClosure.collatz_master_theorem_25 : _)
#check (CollatzGaussClosure.no_minimalCounterexample_25 : _)
