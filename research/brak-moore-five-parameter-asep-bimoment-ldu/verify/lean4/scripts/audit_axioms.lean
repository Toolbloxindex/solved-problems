import BrakMooreASEP

open BrakMooreASEP

-- Scalar rational identities (Propositions 3.1-3.3 foundations)
#print axioms d'_zero
#print axioms e'_zero
#print axioms right_bdry_k0
#print axioms left_bdry_k0
#print axioms e'_add_ac_X_d'
#print axioms q_e'_add_ac_X_d'
#print axioms diag_plus_one_id
#print axioms diag_minus_one_id
#print axioms cancel_gCurr
#print axioms cancel_gPrev
#print axioms diag_zero_id
#print axioms diag_zero_k0
#print axioms diag_zero_succ

-- Tridiagonal operators, commutator, boundaries, and LDU pairing (Lemma 2.1, Props. 3.2-3.3)
#print axioms sd_se_comm
#print axioms right_bdry_op
#print axioms left_bdry_op
#print axioms sd_pow_eval_zero
#print axioms se_pow_single_zero
#print axioms ldu_bilinear_pairing

-- ASEP linear functional realization and division-free uniqueness (Prop. 4.1)
#print axioms isASEPFunctional_L_tilde
#print axioms IsHomASEP.bimoment_rec_left
#print axioms IsHomASEP.bimoment_rec_right
#print axioms isASEPFunctional_unique
#print axioms existsUnique_isASEPFunctional

-- Explicit inverses, Theorem 1 (parts (i)-(iii)), LDU uniqueness, Corollary 1(a), and Remark 4.2
#print axioms LMat_mul_LInv
#print axioms LSub_mul_LInvSub
#print axioms LInvSub_mul_LSub
#print axioms LInv_mul_LMat
#print axioms USub_mul_UInvSub
#print axioms UInvSub_mul_USub
#print axioms bimoment_ldu_entrywise
#print axioms bimoment_ldu_submatrix
#print axioms DSeq_eq_qpoch
#print axioms bimoment_det_formula
#print axioms brak_moore_conjecture_one
#print axioms ldu_unique
#print axioms unlocked_cor1_a
#print axioms LBEntry_eq_D_mul_U
#print axioms eq326_corrected_recursion
#print axioms eq326_printed_discrepancy

-- Non-vacuity controls: generic ℚ(q,a,b,c,d), concrete ℚ & physical ASEP benchmarks, 3-parameter limit
#print axioms generic_nonDeg
#print axioms generic_g_ne_zero
#print axioms generic_brak_moore_unconditional
#print axioms generic_eq326_printed_ne_zero
#print axioms rat_witness_nonDeg
#print axioms rat_witness_nontrivial_det
#print axioms phys_witness_nonDeg
#print axioms phys_witness_benchmark
#print axioms three_param_nonDeg
#print axioms d'_three_param
#print axioms e'_three_param
#print axioms g_three_param
#print axioms three_param_det_collapse
