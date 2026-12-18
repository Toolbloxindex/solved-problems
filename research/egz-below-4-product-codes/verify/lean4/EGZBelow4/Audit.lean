import EGZBelow4

/-!
# Axiom Audit for `EGZBelow4`

Verifies that `egz_below_4_master` and every individual lemma, theorem, and concrete witness
depend exclusively on the three standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`
(with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms).
-/

-- Master Bundle
#print axioms EGZBelow4.egz_below_4_master

-- Lemma 2.1 (`lem:ring`) and Lemma 2.2 (`lem:hz`)
#print axioms EGZBelow4.Tgen_pow_eq_zero
#print axioms EGZBelow4.Xbasis_eq_sum_Tmonom
#print axioms EGZBelow4.augIdeal_pow_eq_span
#print axioms EGZBelow4.finrank_quot_augIdeal_pow
#print axioms EGZBelow4.augIdeal_pow_olsonCap_ne_bot
#print axioms EGZBelow4.augIdeal_pow_olsonCap_succ_eq_bot
#print axioms EGZBelow4.augIdeal_pow_pow_eq_bot_iff
#print axioms EGZBelow4.augIdeal_pow_tight
#print axioms EGZBelow4.elemSymm_add_const
#print axioms EGZBelow4.han_zhang_coeff_mod_p
#print axioms EGZBelow4.elemSymm_han_zhang_cancel

-- Theorem 1 (`thm:main`)
#print axioms EGZBelow4.sLenConst_mixed_pgroup_primePow_le
#print axioms EGZBelow4.egzConst_mixed_pgroup_le
#print axioms EGZBelow4.egzConst_fin_zmod_prime_le
#print axioms EGZBelow4.gConst_fin_zmod_prime_le
#print axioms EGZBelow4.wConst_fin_zmod_prime_le
#print axioms EGZBelow4.sLenConst_submult
#print axioms EGZBelow4.egzConst_submult
#print axioms EGZBelow4.egzConst_fin_zmod_composite_le
#print axioms EGZBelow4.MCount_le_Gamma_pow
#print axioms EGZBelow4.bp_le_Gamma_pow
#print axioms EGZBelow4.egzConst_fin_zmod_prime_le_Gamma
#print axioms EGZBelow4.egzConst_fin_zmod_composite_le_Gamma
#print axioms EGZBelow4.Gamma_explicit_bounds
#print axioms EGZBelow4.tendsto_bp_rpow_inv
#print axioms EGZBelow4.two_mul_bp_eq_centralBinom
#print axioms EGZBelow4.two_mul_bp_lt_han_zhang

-- Theorem 2 (`thm:flex`)
#print axioms EGZBelow4.unequal_subspace_extraction
#print axioms EGZBelow4.sLenConst_cap_prune_add
#print axioms EGZBelow4.sLenConst_cap_prune
#print axioms EGZBelow4.egzConst_degree_split
#print axioms EGZBelow4.egzConst_fin_zmod_two_eq
#print axioms EGZBelow4.chainDelta_swap_adj
#print axioms EGZBelow4.chainDelta_sorted_le_perm
#print axioms EGZBelow4.egzConst_primeLayer_chain_le
#print axioms EGZBelow4.egzConst_optimal_primeLayer_chain
#print axioms EGZBelow4.etaConst_le_egzConst_sub
#print axioms EGZBelow4.etaConst_primeLayer_chain_le
#print axioms EGZBelow4.witness_C2_C6_C12
#print axioms EGZBelow4.witness_C2_8_C64

-- Theorem 3 (`thm:hollow`) and Mirandola-Zemor Code Kneser
#print axioms EGZBelow4.finrank_le_finrank_codePowPos
#print axioms EGZBelow4.code_kneser
#print axioms EGZBelow4.iterated_code_kneser
#print axioms EGZBelow4.hollow_card_le
#print axioms EGZBelow4.hollow_card_le_two_mul_bp_sub_one
#print axioms EGZBelow4.wConst_fin_zmod_prime_le_product_code
#print axioms EGZBelow4.wConst_fin_zmod_odd_prime_le
#print axioms EGZBelow4.witness_hollow_F3_4
#print axioms EGZBelow4.witness_hollow_F3_5
#print axioms EGZBelow4.witness_hollow_F3_6

-- Theorem 4 (`thm:lucas`)
#print axioms EGZBelow4.choose_add_ne_zero_mod_p_iff
#print axioms EGZBelow4.lucas_survival_at_pPart
#print axioms EGZBelow4.lucas_cancellation_iff
#print axioms EGZBelow4.lucas_minimal_M
#print axioms EGZBelow4.weighted_squarefree_obstruction
#print axioms EGZBelow4.sLenConst_pgroup_prescribed_le
#print axioms EGZBelow4.sLenConst_pgroup_eq_add_olsonCap
#print axioms EGZBelow4.sLenConst_fin_zmod_mul_le_Gamma
#print axioms EGZBelow4.sLenConst_compAlloc_le

-- Theorem 5 (`thm:weighted`)
#print axioms EGZBelow4.coeff_expPoly_comp_logPoly
#print axioms EGZBelow4.one_add_pow_eq_exp_log
#print axioms EGZBelow4.eval_redMonom_eq_zero_of_forall
#print axioms EGZBelow4.logAut_augIdealF_pow
#print axioms EGZBelow4.Xbasis_eq_sum_ZmonomF
#print axioms EGZBelow4.weightedElem_eq_sum_ZmonomF
#print axioms EGZBelow4.finrank_span_weightedElem_quot
#print axioms EGZBelow4.sWeightedConst_le_bW
#print axioms EGZBelow4.coset_uniform_averaging
#print axioms EGZBelow4.sWeightedConst_signed_le
#print axioms EGZBelow4.witness_signed_F3_2
#print axioms EGZBelow4.witness_signed_F5_4
#print axioms EGZBelow4.witness_signed_F7_4
