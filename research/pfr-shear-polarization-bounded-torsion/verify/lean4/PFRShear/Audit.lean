import PFRShear

/-!
# Axiom Audit for `PFRShear`

Runs `#print axioms` on every public `theorem` across all 15 library modules
of `PFRShear` (215 theorems total), confirming that every proof depends only
on the standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`)
or no axioms at all for pure computational certificates.
-/

-- Entropy.lean (11)
#print axioms PFRShear.chain_rule
#print axioms PFRShear.mutInfo_eq_klDiv
#print axioms PFRShear.mutInfo_nonneg
#print axioms PFRShear.mutInfo_eq_zero_iff
#print axioms PFRShear.condMutInfo_eq_sum
#print axioms PFRShear.condMutInfo_nonneg
#print axioms PFRShear.common_function_submod
#print axioms PFRShear.shannonH_map_convAdd_sub_le
#print axioms PFRShear.submodularity_convolution
#print axioms PFRShear.ruzsa_triangle
#print axioms PFRShear.convAdd_entropy_eq_avg_iff

-- Defs.lean (5)
#print axioms PFRShear.AdmissiblePenalty.admissible_any
#print axioms PFRShear.AdmissiblePenalty.tv_continuity
#print axioms PFRShear.isCompact_simplex
#print axioms PFRShear.continuous_penalty_on_simplex
#print axioms PFRShear.exists_maximizer_pair

-- KLPenalty.lean (4)
#print axioms PFRShear.klInf_uniformSubgroup
#print axioms PFRShear.covering_of_kl_bound
#print axioms PFRShear.covering_of_klDiffCap
#print axioms PFRShear.covering_of_klSumCap

-- ChainLift.lean (10)
#print axioms PFRShear.shannonH_chain_pi
#print axioms PFRShear.mutInfo_chain_pi
#print axioms PFRShear.AdmissiblePenalty.chainLift_val_add_shannonH_le
#print axioms PFRShear.AdmissiblePenalty.chainLift_pi
#print axioms PFRShear.penMinSubgroup_chainLift_ge
#print axioms PFRShear.ensemble_rule_of_diffCap
#print axioms PFRShear.IsDiffCap.to_cyclicCap
#print axioms PFRShear.one_law_of_diffCap
#print axioms PFRShear.two_law_of_pairCap
#print axioms PFRShear.IsDiffCap.to_pairCap_two

-- Extremal.lean (9)
#print axioms PFRShear.condGapSign_admissible_cond
#print axioms PFRShear.condGapSym_ge_sub_condMutInfo
#print axioms PFRShear.condGapSym_ge_gapSym_sub_mutInfo
#print axioms PFRShear.exists_extremalCtx_of_not_pairCap
#print axioms PFRShear.isPairCap_of_no_extremalCtx
#print axioms PFRShear.endpoint_step_full
#print axioms PFRShear.endpoint_two_step
#print axioms PFRShear.endpoint_fixed_sign_iter
#print axioms PFRShear.projection_estimate

-- BinomialLower.lean (29)
#print axioms PFRShear.binomLaw_moment2
#print axioms PFRShear.binomLaw_moment4
#print axioms PFRShear.one_sub_binEntropy_le
#print axioms PFRShear.shannonH_binomLaw_sub
#print axioms PFRShear.shannonH_binomLaw_step_le
#print axioms PFRShear.shannonH_binomLaw_le
#print axioms PFRShear.shannonH_binomLaw_double_sub_le
#print axioms PFRShear.shannonH_binomLaw_sub_modBinomLaw
#print axioms PFRShear.modBinomLaw_convAdd
#print axioms PFRShear.modBinomLaw_convSub
#print axioms PFRShear.shannonH_modBinomLaw_convAdd_sub_le
#print axioms PFRShear.shannonH_modBinomLaw_convSub_sub_le
#print axioms PFRShear.choose_div_two_pow_le_inv_sqrt
#print axioms PFRShear.modBinomLaw_maxCosetMass_le
#print axioms PFRShear.modBinomLaw_maxCosetMass_le_two_sqrt
#print axioms PFRShear.subgroupKL_modBinomLaw_ge
#print axioms PFRShear.kl_lower_bound_binomial
#print axioms PFRShear.constCKLDiff_ge_binomial
#print axioms PFRShear.constCKLSum_ge_binomial
#print axioms PFRShear.constCKL_ge_binomial
#print axioms PFRShear.binomialLowerBound_sub_tendsto_zero
#print axioms PFRShear.binomialLowerBound_div_logb_tendsto_one
#print axioms PFRShear.binary_kl_witness_bounds
#print axioms PFRShear.binary_kl_gt_six_fifths
#print axioms PFRShear.constCKLDiff_two_gt_six_fifths
#print axioms PFRShear.constCKLSum_two_gt_six_fifths
#print axioms PFRShear.constCKL_two_gt_six_fifths
#print axioms PFRShear.binary_one_law_gt_117_100
#print axioms PFRShear.binary_two_law_gt_117_50

-- Mod4AndTypeClass.lean (6)
#print axioms PFRShear.mod4_factorization
#print axioms PFRShear.isKLDiffCap_to_isDiffCap
#print axioms PFRShear.isKLSumCap_to_isSumCap
#print axioms PFRShear.constCKLDiff_eq_constB
#print axioms PFRShear.constCKLSum_eq_constBPlus
#print axioms PFRShear.constCKL_eq_max_constB

-- U3Inverse.lean (25)
#print axioms PFRShear.u3Norm8_eq_u3CubeAvg
#print axioms PFRShear.u3Weight_symp_self_dual
#print axioms PFRShear.sum_u3Weight_coset_le
#print axioms PFRShear.u3SubLaw_cosetMass_le
#print axioms PFRShear.u3SubLaw_maxCosetMass
#print axioms PFRShear.u3TriangleZ_eq_mul_sum_cube
#print axioms PFRShear.u3TriangleZ_ge_sq
#print axioms PFRShear.u3TriangleLaw_condDiff_le
#print axioms PFRShear.u3_subgroup_of_cyclicCap
#print axioms PFRShear.u3_subgroup_of_diffCap
#print axioms PFRShear.u3_subgroup_binary_cyclic
#print axioms PFRShear.nonempty_sympDecomp
#print axioms PFRShear.sum_norm_innerV_weylOp_isoBasis
#print axioms PFRShear.sum_u3Weight_le_mul_rad
#print axioms PFRShear.subgroupMass_sympRad_ge
#print axioms PFRShear.exists_isotropic_subgroup_of_cyclicCap
#print axioms PFRShear.exists_symmetric_graph_of_isotropic
#print axioms PFRShear.classical_of_fourthRoot
#print axioms PFRShear.u3_inverse_of_diffCap
#print axioms PFRShear.u3_inverse_binary_fourthRoot
#print axioms PFRShear.u3_inverse_binary_classical
#print axioms PFRShear.u3_inverse_binary_classical_small
#print axioms PFRShear.energy_to_subgroup_of_cyclicCap
#print axioms PFRShear.energy_to_subgroup_of_diffCap
#print axioms PFRShear.energy_to_subgroup_binary

-- Polarization.lean (27)
#print axioms PFRShear.initialShearPair_delta_le_sharp
#print axioms PFRShear.initialShearPair_delta_le
#print axioms PFRShear.initialShearPair_mutInfo_le
#print axioms PFRShear.ruzsaDiff_self_avg_le
#print axioms PFRShear.shannonH_Q_sub_Q_le
#print axioms PFRShear.symSumQ_double_step
#print axioms PFRShear.ruzsa_binary_reduce
#print axioms PFRShear.initialShearA_general_mask_bound
#print axioms PFRShear.initialShearA_thetaBound
#print axioms PFRShear.initialShearA_asymptotic_six_L
#print axioms PFRShear.stateJ_lower_bound
#print axioms PFRShear.stateE_lower_bound
#print axioms PFRShear.polarE_lower_bound
#print axioms PFRShear.shear_polarization_large_step_contradiction
#print axioms PFRShear.shear_polarization_interval_contradiction
#print axioms PFRShear.polar_check_48L
#print axioms PFRShear.polar_check_16L_120
#print axioms PFRShear.polar_check_12L_300
#print axioms PFRShear.polar_check_10L_1500_part1
#print axioms PFRShear.polar_check_10L_1500_part2
#print axioms PFRShear.polar_check_10L_1500_part3
#print axioms PFRShear.polar_check_10L_1500_part4
#print axioms PFRShear.pairCap_48L
#print axioms PFRShear.pairCap_16L_120
#print axioms PFRShear.pairCap_12L_300
#print axioms PFRShear.pairCap_10L_1500
#print axioms PFRShear.eventual_six_L

-- UniformHadamard.lean (16)
#print axioms PFRShear.doubling_of_Q_linComb
#print axioms PFRShear.doubling_pow_of_Q_linComb
#print axioms PFRShear.symMask_two_entropy
#print axioms PFRShear.symMask_entropy_bound
#print axioms PFRShear.shannonH_uhDyadicSum_le
#print axioms PFRShear.submodularity_convPow
#print axioms PFRShear.symMask_diminishing_returns
#print axioms PFRShear.shannonH_dyadic_mask_le
#print axioms PFRShear.ten_coord_t_bound
#print axioms PFRShear.growthGap_pos_for_all_L
#print axioms PFRShear.uniform_44L_pairCap
#print axioms PFRShear.whSign_mul_sum
#print axioms PFRShear.whApply_whApply
#print axioms PFRShear.walsh_hadamard_telescoping
#print axioms PFRShear.walsh_hadamard_initial_bound
#print axioms PFRShear.walsh_hadamard_polar_arith

-- CertData.lean (38)
#print axioms PFRShear.CertData.RowTree.all_branch
#print axioms PFRShear.CertData.pairPerms6_valid
#print axioms PFRShear.CertData.pairPerms4_valid
#print axioms PFRShear.CertData.cert2_verified
#print axioms PFRShear.CertData.cert3_verified
#print axioms PFRShear.CertData.binCert0_verified
#print axioms PFRShear.CertData.binCert1_verified
#print axioms PFRShear.CertData.binCert2_verified
#print axioms PFRShear.CertData.binCert3_verified
#print axioms PFRShear.CertData.four_head_verified
#print axioms PFRShear.CertData.four_basic_c0
#print axioms PFRShear.CertData.four_basic_c1
#print axioms PFRShear.CertData.four_basic_c2
#print axioms PFRShear.CertData.four_basic_c3
#print axioms PFRShear.CertData.four_space_c0
#print axioms PFRShear.CertData.four_space_c1
#print axioms PFRShear.CertData.four_space_c2
#print axioms PFRShear.CertData.four_space_c3
#print axioms PFRShear.CertData.four_dist_c0
#print axioms PFRShear.CertData.four_dist_c1
#print axioms PFRShear.CertData.four_dist_c2
#print axioms PFRShear.CertData.four_dist_c3
#print axioms PFRShear.CertData.four_obstruction_verified
#print axioms PFRShear.CertData.four_diag_head_verified
#print axioms PFRShear.CertData.four_diag_basic_c0
#print axioms PFRShear.CertData.four_diag_basic_c1
#print axioms PFRShear.CertData.four_diag_basic_c2
#print axioms PFRShear.CertData.four_diag_basic_c3
#print axioms PFRShear.CertData.four_diag_sub_c0
#print axioms PFRShear.CertData.four_diag_sub_c1
#print axioms PFRShear.CertData.four_diag_sub_c2
#print axioms PFRShear.CertData.four_diag_sub_c3
#print axioms PFRShear.CertData.four_diag_flags_c0
#print axioms PFRShear.CertData.four_diag_flags_c1
#print axioms PFRShear.CertData.four_diag_flags_c2
#print axioms PFRShear.CertData.four_diag_flags_c3
#print axioms PFRShear.CertData.four_diag_pairs_verified
#print axioms PFRShear.CertData.four_diagonal_verified

-- PairCert.lean (7)
#print axioms PFRShear.pairPerms6Trie_valid
#print axioms PFRShear.verifyPairCert_sound
#print axioms PFRShear.cert3_pairCap
#print axioms PFRShear.cert3_diff_and_sumCap
#print axioms PFRShear.cert3_one_law
#print axioms PFRShear.cert3_two_law
#print axioms PFRShear.cert2_pairCap

-- BinaryCert.lean (13)
#print axioms PFRShear.binCert0_masksValid
#print axioms PFRShear.binCert1_masksValid
#print axioms PFRShear.binCert2_masksValid
#print axioms PFRShear.binCert3_masksValid
#print axioms PFRShear.BinCtx.verifyBinCert_sound
#print axioms PFRShear.isBinSystemCap_one
#print axioms PFRShear.binary_diffCap_11_2
#print axioms PFRShear.binary_cyclicCap_3_6
#print axioms PFRShear.binary_cyclicCap_23_5
#print axioms PFRShear.binary_cyclicCap_99_16
#print axioms PFRShear.binary_pairCap_13_2
#print axioms PFRShear.binary_one_law_15_4
#print axioms PFRShear.binary_two_law_19_2

-- FiniteCert.lean (7)
#print axioms PFRShear.four_move_b0_c0
#print axioms PFRShear.four_move_b0_c1
#print axioms PFRShear.four_move_b0_c2
#print axioms PFRShear.four_move_b0_c3
#print axioms PFRShear.four_move_b0_verified
#print axioms PFRShear.four_variable_obstruction
#print axioms PFRShear.four_diagonal_obstruction

-- Main.lean (8)
#print axioms PFRShear.binary_sumCap_11_2
#print axioms PFRShear.mod4_bound_17
#print axioms PFRShear.caps_at_bBound
#print axioms PFRShear.asymptotic_27_5_pairCap
#print axioms PFRShear.theorem_1_bounded_torsion_pfr
#print axioms PFRShear.theorem_2_lower_and_type_class
#print axioms PFRShear.theorem_3_u3_inverse_and_energy
#print axioms PFRShear.pfr_shear_master
