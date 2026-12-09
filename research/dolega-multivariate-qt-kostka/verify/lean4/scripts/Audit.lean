import Dolega

/-!
# Full Kernel-Dependency Audit (`#print axioms`)

Verifies that EVERY headline theorem, lemma, and non-vacuity witness across all 16 `Dolega`
modules depends strictly on the three standard Lean 4 / Mathlib kernel foundations
`[propext, Classical.choice, Quot.sound]` (or a subset thereof), with zero custom postulates
and zero `sorryAx`.
-/

-- Section 1: Flagship Main Results (`paper.tex` Theorem 1, Corollary 2, Remark 1)
#print axioms Dolega.theorem_1_main
#print axioms Dolega.corollary_2_dolega_conjecture_1_6
#print axioms Dolega.remark_1_strong_factorization
#print axioms Dolega.remark_1_equal_inputs_Sr_Sn_action
#print axioms Dolega.procesiComplex_acyclic_and_finite
#print axioms Dolega.topCohomBigradedRep_spec

-- Section 2: Core Geometric & Homological Lemmas (`paper.tex` Lemmas 3, 4, 5, 6, 7)
#print axioms Dolega.procesiQuot_disjoint_splitting
#print axioms Dolega.procesiQuotBaseChangeEquiv
#print axioms Dolega.lemma_4_global_freeness
#print axioms Dolega.lemma_5_inclusions_and_collapse
#print axioms Dolega.punctured_exactness_of_stratum_collapse
#print axioms Dolega.depth_acyclicity

-- Section 3: Minimal Odd Free Lie Cobar Complex & Filtered QI (`paper.tex` Proposition 8)
#print axioms Dolega.proposition_8_filtered_qi
#print axioms Dolega.oddLieSummandEquiv
#print axioms Dolega.openPart_int_cohomology
#print axioms Dolega.skyscraper_cone_exact
#print axioms Dolega.dSplit_comp_dSplit
#print axioms Dolega.lieDiff_comp_lieDiff
#print axioms Dolega.liePhi_comm_diff
#print axioms Dolega.chainLieElem_combChain

-- Section 4: Foundations (Partitions, Specht/Frobenius, Symmetric Functions, Garsia-Haiman)
#print axioms Dolega.hall_chain_formula
#print axioms Dolega.cumulant_eq_zero_of_empty
#print axioms Dolega.spechtRep_isIrreducible
#print axioms Dolega.spechtRep_non_iso
#print axioms Dolega.spechtChar_orthonormal
#print axioms Dolega.frobRep_indBoxProdRep
#print axioms Dolega.integralForm_cumulant_positivity
#print axioms Dolega.garsiaHaimanBigradedRep_isFiniteDim
#print axioms Dolega.garsiaHaimanBigradedRep_hasTDegreeBound
#print axioms Dolega.garsiaHaimanBigradedRep_empty

-- Section 5: Non-Vacuity Witnesses & Concrete Controls (`paper.tex` Example 1 & Table 1)
#print axioms Dolega.procesiQuot_rank1_hasPerfectPairing
#print axioms Dolega.procesiQuot_rank2_prod_hasPerfectPairing
#print axioms Dolega.blockProcesi_empty_hasPerfectPairing
#print axioms Dolega.blockProcesi_singleton_hasPerfectPairing
#print axioms Dolega.table1_tDegree_bounds
#print axioms Dolega.bell_numbers_1_to_4
#print axioms Dolega.oddLie_exact_ranks_2_3_4
#print axioms Dolega.chainComplex_exact_ranks_2_3_4
#print axioms Dolega.hall_chain_formula_r3_bot
#print axioms Dolega.pow_p1_eq_sum_dim_schur
#print axioms Dolega.schur_1_eq
#print axioms Dolega.schur_2_and_11_eq
#print axioms Dolega.schur_1_sq
#print axioms Dolega.schur_deg3_eq
#print axioms Dolega.schur_pieri_deg3
#print axioms Dolega.normalizedCumulant_r2_singletons
#print axioms Dolega.normalizedCumulant_r3_singletons
#print axioms Dolega.example_r2_singletons_exact
#print axioms Dolega.example_1_r3_singletons_exact
#print axioms Dolega.example_empty_partition_vanishing
