import SierksmaTv42

/-!
# Axiom Audit for `SierksmaTv42`

Verifies that every main theorem, lemma, remark, and finite certificate depends only
on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
-/

-- Theorem 1 (`thm:planar`): Planar four-part Sierksma conjecture `Tv_4(2) = 36`
#print axioms SierksmaTv42.theorem_planar_lower
#print axioms SierksmaTv42.theorem_planar
#print axioms SierksmaTv42.generic_tverbergCount_ge_36
#print axioms SierksmaTv42.dense_isGeneric

-- Theorem 2 (`thm:highdim`): All-dimensional exponential lower bound for `r = 4`
#print axioms SierksmaTv42.theorem_highdim_all
#print axioms SierksmaTv42.theorem_highdim
#print axioms SierksmaTv42.theorem_highdim_Tv
#print axioms SierksmaTv42.theorem_highdim_liminf

-- Remark 1.3 (`rem:sharp`): Sharp simplex-and-barycenter upper-bound witness (`6^d`)
#print axioms SierksmaTv42.tverbergCount_simplexBarycenter
#print axioms SierksmaTv42.Tv_four_le
#print axioms SierksmaTv42.Tv_four_two_le

-- Section 2 & Lemma 2.1 (`lem:cancel`): Angular words, Birch formula, and segment cancellation
#print axioms SierksmaTv42.generic_tverbergCount_eq_sum_triPartCount
#print axioms SierksmaTv42.triPartCount_eq_birch
#print axioms SierksmaTv42.lemma_segment_cancellation

-- Section 3 & Lemma 3.1 (`lem:local`): Table 1 seeds, 960-case certificate, histograms, Eq. (3.3)
#print axioms SierksmaTv42.seedOrbits_consistent
#print axioms SierksmaTv42.potP_nonzero_count
#print axioms SierksmaTv42.potQ_nonzero_count
#print axioms SierksmaTv42.lemma_local_point
#print axioms SierksmaTv42.lemma_local_crossing
#print axioms SierksmaTv42.point_B_histogram
#print axioms SierksmaTv42.point_X_histogram
#print axioms SierksmaTv42.point_Z_histogram
#print axioms SierksmaTv42.crossing_B_histogram
#print axioms SierksmaTv42.crossing_X_histogram
#print axioms SierksmaTv42.crossing_Z_histogram
#print axioms SierksmaTv42.lemma_local_illustration
#print axioms SierksmaTv42.rounding_exclusion

-- Section 4 & Lemma 4.1 (`lem:replace`): F_4 lifting, parity replacement, invariant form `B_u`
#print axioms SierksmaTv42.card_qualifyingWords_liftConfig
#print axioms SierksmaTv42.lemma_parity_replacement
#print axioms SierksmaTv42.formB_eq_of_isRegular
#print axioms SierksmaTv42.rank_formBMap_le_six_mul_tverbergCount

-- Section 5 & Lemma 5.1 (`lem:homology`): Triple subspace, Eq. (5.3), homology dimension, ranks 1..8
#print axioms SierksmaTv42.exists_regular_simplex_words
#print axioms SierksmaTv42.tp_translate
#print axioms SierksmaTv42.single_triple_gram
#print axioms SierksmaTv42.rank_formBMap_D_inter_kerL
#print axioms SierksmaTv42.lemma_homology_rank_eq
#print axioms SierksmaTv42.lemma_homology_dim
#print axioms SierksmaTv42.L_op_ranks_1_to_8

-- Master bundled theorem
#print axioms SierksmaTv42.sierksma_tv42_master
