import DavenportIncidence

/-!
# Axiom Audit for `DavenportIncidence`

Verifies that the master theorem bundle and every individual lemma, theorem,
and corollary depend exclusively on Lean's standard foundational axioms
(subsets of `[propext, Classical.choice, Quot.sound]`).
-/

-- Master Bundle
#print axioms DavenportIncidence.davenport_incidence_master

-- Section 2: Definitions and Basic Properties (Defs.lean)
#print axioms DavenportIncidence.exists_invariantFactors
#print axioms DavenportIncidence.davenportStar_le_davenportConst
#print axioms DavenportIncidence.kappa_zero_eq_davenportConst

-- Section 2: Preliminaries (Prelim.lean: lem:prelim, lem:indicator, Olson, PRT Theorem A)
#print axioms DavenportIncidence.incidenceIdentity_iff_eval_poly
#print axioms DavenportIncidence.hasIncidenceIdentity_iff_not_hasSeparator
#print axioms DavenportIncidence.short_zero_lifting
#print axioms DavenportIncidence.disjoint_blocks_identity
#print axioms DavenportIncidence.forall_hasIncidenceIdentity_of_le
#print axioms DavenportIncidence.kappa_eq_zmod_of_charP
#print axioms DavenportIncidence.kappa_eq_rat_of_charZero
#print axioms DavenportIncidence.davenportConst_eq_davenportStar_of_isPGroup
#print axioms DavenportIncidence.davenportConst_elemAbelian_two
#print axioms DavenportIncidence.indicatorPoly_degree_le
#print axioms DavenportIncidence.indicatorPoly_eval_indVec
#print axioms DavenportIncidence.indicatorPoly_eval_zero
#print axioms DavenportIncidence.hasIncidenceIdentity_prod_pgroup
#print axioms DavenportIncidence.prt_transfer_davenport_le
#print axioms DavenportIncidence.prt_transfer_int_davenport_le

-- Section 3: Theorem 1 (CharP.lean: thm:charp)
#print axioms DavenportIncidence.det_binomial_scaled
#print axioms DavenportIncidence.kappa_prod_pgroup_le
#print axioms DavenportIncidence.davenportConst_add_le_kappa
#print axioms DavenportIncidence.kappa_pgroup_zmod_eq
#print axioms DavenportIncidence.kappa_pgroup_charP_eq
#print axioms DavenportIncidence.non_homocyclic_lower_bound

-- Section 4: Theorem 2 (Fourier.lean: thm:fourier)
#print axioms DavenportIncidence.exists_cyclotomic_retraction
#print axioms DavenportIncidence.cyclotomicFourierIdentity
#print axioms DavenportIncidence.sphere_packing_identity
#print axioms DavenportIncidence.binaryCoveringRadiusIdentity
#print axioms DavenportIncidence.binaryCoveringRadiusIdentity_pm_one
#print axioms DavenportIncidence.exists_pm_one_identity_of_coveringRadius
#print axioms DavenportIncidence.sphere_packing_binary_pm_one
#print axioms DavenportIncidence.hyperplaneFourierIdentity

-- Section 5: Lemma 4.1 (SimplexDet.lean: lem:det)
#print axioms DavenportIncidence.abs_det_simplexMatrix

-- Section 5: Theorem 3 (Hamming.lean: thm:hamming)
#print axioms DavenportIncidence.sum_hammingCol_eq_zero_iff
#print axioms DavenportIncidence.hamming_simplex_lower_bound
#print axioms DavenportIncidence.kappa1SphereMin_eq
#print axioms DavenportIncidence.exact_kappa_one_elemTwo_pm_one
#print axioms DavenportIncidence.exact_kappa_one_elemTwo

-- Section 6: Theorem 4 and Corollary 4.1 (RankFour.lean: thm:c24, cor:c24)
#print axioms DavenportIncidence.c24_integral_hierarchy
#print axioms DavenportIncidence.kappa_c24_exact
#print axioms DavenportIncidence.cor_c24_davenport_prod
#print axioms DavenportIncidence.cor_c24_rank_four_bound
#print axioms DavenportIncidence.cor_c24_rank_le_four
#print axioms DavenportIncidence.cor_c24_homocyclic
#print axioms DavenportIncidence.cor_c24_concrete_examples

-- Section 7: Lemma 6.1 and Theorem 5 (GeneralRank.lean: lem:binom-mono, thm:general-r)
#print axioms DavenportIncidence.binom_tail_step_nat
#print axioms DavenportIncidence.central_binom_tail_mono
#print axioms DavenportIncidence.binom_tail_ratio_mono_nat
#print axioms DavenportIncidence.general_r_integral_hierarchy
#print axioms DavenportIncidence.cosh_le_exp_sq_div_two
#print axioms DavenportIncidence.cConst_le_ceil_sqrt
#print axioms DavenportIncidence.general_r_davenport_bound
#print axioms DavenportIncidence.cConst_small_values
