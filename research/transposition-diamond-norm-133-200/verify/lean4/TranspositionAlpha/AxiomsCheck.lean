import TranspositionAlpha

/-!
# Axiom Audit for the Complete Transposition 0.6578 Formalization

This file runs `#print axioms` on every numbered theorem, proposition, lemma, corollary,
remark, and exact certificate across all 12 modules of `TranspositionAlpha`.
Every single declaration must depend exclusively on the three standard Lean 4 axioms:
`[propext, Classical.choice, Quot.sound]`.
-/

open TranspositionAlpha

-- Theorem 1 (Master theorem and Eq. (1.1), Parts (i), (ii), (iii), and Abstract gap closure)
#print axioms TranspositionAlpha.theorem_1
#print axioms TranspositionAlpha.main_chain
#print axioms TranspositionAlpha.main_part_i
#print axioms TranspositionAlpha.main_part_ii
#print axioms TranspositionAlpha.main_part_iii
#print axioms TranspositionAlpha.gap_closed_gt_6995_percent

-- Section 2: Exact operator reductions and qubit identities (Proposition 2.1)
#print axioms TranspositionAlpha.alphaHPTA_eq_beta
#print axioms TranspositionAlpha.alphaCPTP_eq_betaOne
#print axioms TranspositionAlpha.diamondNorm_eq_one_of_isCPTP
#print axioms TranspositionAlpha.diamondNorm_transposeMap
#print axioms TranspositionAlpha.qubit_traceNorm_partialTranspose_eq
#print axioms TranspositionAlpha.qubit_transpositionRatio_eq_half
#print axioms TranspositionAlpha.qubit_unitary_transpositionRatio_eq_half
#print axioms TranspositionAlpha.qubit_constants_eq_half

-- Section 3: Two-purification bound, individual unitary diamond norms, and maximizer classification
-- (Propositions 3.1 and 3.2, Remark 4.2)
#print axioms TranspositionAlpha.traceNorm_partialTranspose_pureState
#print axioms TranspositionAlpha.opNorm_hermSignMat
#print axioms TranspositionAlpha.traceNorm_partialTranspose_pureState_sub_unitary
#print axioms TranspositionAlpha.transpositionRatio_unitary_le_kVal
#print axioms TranspositionAlpha.fourierUnitary_attains_kVal
#print axioms TranspositionAlpha.alphaUnitary_eq_kVal
#print axioms TranspositionAlpha.betaRankTwo_eq_kVal
#print axioms TranspositionAlpha.kVal_lt_two_div_pi
#print axioms TranspositionAlpha.kVal_strictMono
#print axioms TranspositionAlpha.tendsto_kVal
#print axioms TranspositionAlpha.diamondNorm_transpose_id_sub_adUnitary
#print axioms TranspositionAlpha.diamondNorm_id_sub_adUnitary
#print axioms TranspositionAlpha.two_pure_equality_classification
#print axioms TranspositionAlpha.rankTwo_extremizer_classification
#print axioms TranspositionAlpha.unitary_maximizer_classification
#print axioms TranspositionAlpha.fourier_fixed_witness_dual_certificate

-- Section 4: Hahn-Banach optimality, minimax identity, and marginal identity (Proposition 4.1)
#print axioms TranspositionAlpha.exists_beta_optimizer
#print axioms TranspositionAlpha.exists_hahn_banach_decomposition
#print axioms TranspositionAlpha.hahn_banach_optimality
#print axioms TranspositionAlpha.beta_minimax_identity
#print axioms TranspositionAlpha.marginal_identity_and_cauchy_schwarz

-- Section 5: Discrepancy estimates and quadratic leading-vector inequality (Lemma 5.1, Proposition 5.2)
#print axioms TranspositionAlpha.LeadingData.hs_purity_bounds
#print axioms TranspositionAlpha.LeadingData.op_bound_and_h_le
#print axioms TranspositionAlpha.LeadingData.discrepancy_estimates
#print axioms TranspositionAlpha.LeadingData.quadratic_discrepancy_raw
#print axioms TranspositionAlpha.LeadingData.quadratic_discrepancy_inequality
#print axioms TranspositionAlpha.exists_leadingData

-- Section 6: Elementary scalar certificates (Proposition 6.1, Table 2) and
-- sharper finite-dimensional bounds for d = 3, 4, 5, 6 (Proposition 6.2, Table 3)
#print axioms TranspositionAlpha.beta_lt_of_scalar_cert
#print axioms TranspositionAlpha.scalar_cert_d3
#print axioms TranspositionAlpha.scalar_cert_d4
#print axioms TranspositionAlpha.scalar_cert_d5
#print axioms TranspositionAlpha.scalar_cert_d6
#print axioms TranspositionAlpha.scalar_cert_uniform
#print axioms TranspositionAlpha.frac_ell_bound
#print axioms TranspositionAlpha.zeta_strengthened_bounds
#print axioms TranspositionAlpha.beta_lt_of_cert_list
#print axioms TranspositionAlpha.finite_bound_d3
#print axioms TranspositionAlpha.finite_bound_d4
#print axioms TranspositionAlpha.finite_bound_d5
#print axioms TranspositionAlpha.finite_bound_d6

-- Section 7: Weighted product-unitary second moment and degree-8 Bernstein exclusion
-- (Lemmas 7.1, 7.2, 7.3, Table 4, universal 3289/5000 bound)
#print axioms TranspositionAlpha.SMData.weighted_res_bound
#print axioms TranspositionAlpha.SMData.lower_T_bound
#print axioms TranspositionAlpha.SMData.Y2T_expansion
#print axioms TranspositionAlpha.SMData.upper_T_GN_le_zero
#print axioms TranspositionAlpha.SMData.coupled_s_ell_h_bound
#print axioms TranspositionAlpha.SMData.GN_at_hstar_le_zero
#print axioms TranspositionAlpha.exists_s_GN_at_hstar_le_zero
#print axioms TranspositionAlpha.PN2_pos_on_left
#print axioms TranspositionAlpha.PN1_pos_on_right
#print axioms TranspositionAlpha.table4_bernstein_floors
#print axioms TranspositionAlpha.beta_lt_3289_div_5000

-- Section 8: Consequences (Corollary 1.1, Remark 8.1, Corollary 1.2, Remark 8.2)
#print axioms TranspositionAlpha.transpose_conj_isCPTP
#print axioms TranspositionAlpha.diamondNorm_comp_le
#print axioms TranspositionAlpha.diamondNorm_tensorProd_le
#print axioms TranspositionAlpha.diamondNorm_tensorPow_le
#print axioms TranspositionAlpha.holevo_werner_triangle_converse
#print axioms TranspositionAlpha.holevo_werner_threshold_bracket
#print axioms TranspositionAlpha.holevo_werner_direct_swap_converse
#print axioms TranspositionAlpha.shared_marginal_negativity_continuity
#print axioms TranspositionAlpha.necessity_of_shared_marginal
