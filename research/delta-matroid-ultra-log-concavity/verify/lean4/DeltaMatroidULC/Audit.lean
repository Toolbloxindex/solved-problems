import DeltaMatroidULC

/-!
# Standard-Axioms Verification Audit (`DeltaMatroidULC/Audit.lean`)

Runs `#print axioms` on EVERY major theorem, lemma, proposition, corollary, and the master
bundle across all modules of `DeltaMatroidULC`, verifying that every single declaration
depends exclusively on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

-- Master bundle
#print axioms DeltaMatroidULC.delta_matroid_ulc_master

-- Defs.lean: Delta-matroid & Multimatroid foundations + Lemma 2.1
#print axioms DeltaMatroidULC.DeltaMatroid.indepCount_eq_sum_traceCount
#print axioms DeltaMatroidULC.DeltaMatroid.transversalMatroid_rk
#print axioms DeltaMatroidULC.DeltaMatroid.toMultimatroid

-- Spectral.lean: Hyperplane/minor characterizations, Lemma 2.2, Perron-Frobenius, Schur, witnesses
#print axioms DeltaMatroidULC.atMostOnePosEig_iff_hyperplane
#print axioms DeltaMatroidULC.atMostOnePosEig_iff_no_two_pos_orth
#print axioms DeltaMatroidULC.atMostOnePosEig_iff_no_pos_two_minor
#print axioms DeltaMatroidULC.atMostOnePosEig_of_tendsto
#print axioms DeltaMatroidULC.exactlyOnePosEig_of_atMostOne_of_pos
#print axioms DeltaMatroidULC.common_isotropic_row_convex
#print axioms DeltaMatroidULC.symm_perron_frobenius_atMostOnePosEig
#print axioms DeltaMatroidULC.schur_complement_atMostOnePosEig
#print axioms DeltaMatroidULC.partition_matrix_psd
#print axioms DeltaMatroidULC.not_atMostOnePosEig_three_by_three_zero_diag
#print axioms DeltaMatroidULC.not_atMostOnePosEig_four_by_four_block

-- Lorentzian.lean: Lemma 2.3 (coordinate averaging), Proposition 3.1 (directional derivative), ULC
#print axioms DeltaMatroidULC.coord_averaging_lorentzian
#print axioms DeltaMatroidULC.dirDeriv_preserves_lorentzian
#print axioms DeltaMatroidULC.dirDeriv_iterate_preserves_lorentzian
#print axioms DeltaMatroidULC.hessianAt_exactlyOnePosEig_of_squarefree
#print axioms DeltaMatroidULC.ulc_of_squarefree_lorentzian

-- TheoremMain.lean: Dual-matroid Potts base case, Theorem 1, Corollary 1.1, equality cases
#print axioms DeltaMatroidULC.pottsPoly_lorentzian
#print axioms DeltaMatroidULC.multimatroidPoly_pos_lorentzian
#print axioms DeltaMatroidULC.multimatroid_indep_projection_exchange
#print axioms DeltaMatroidULC.multimatroidPoly_mconvex
#print axioms DeltaMatroidULC.multimatroid_weighted_lorentzian
#print axioms DeltaMatroidULC.multimatroid_weighted_ulc
#print axioms DeltaMatroidULC.larson_conjecture_multimatroid
#print axioms DeltaMatroidULC.deltaMatroid_weighted_lorentzian
#print axioms DeltaMatroidULC.deltaMatroidPoly_zero_one
#print axioms DeltaMatroidULC.deltaMatroidPoly_eval_bivariate
#print axioms DeltaMatroidULC.deltaMatroid_weighted_ulc
#print axioms DeltaMatroidULC.larson_conjecture_all_three
#print axioms DeltaMatroidULC.larson_conjecture_nat
#print axioms DeltaMatroidULC.larson_equality_singleton
#print axioms DeltaMatroidULC.larson_equality_full_cube

-- Examples.lean: Matroid-independence enveloping, Morales 63-basis envelope, Duchamp non-sheltered
#print axioms DeltaMatroidULC.IsEnvelopingMatroid.isSheltering
#print axioms DeltaMatroidULC.matroidIndepDeltaMatroid_enveloped
#print axioms DeltaMatroidULC.evenPlusOdd_enveloped
#print axioms DeltaMatroidULC.morales_indepCount
#print axioms DeltaMatroidULC.morales_env_card
#print axioms DeltaMatroidULC.morales_is_enveloped
#print axioms DeltaMatroidULC.duchamp_indepCount
#print axioms DeltaMatroidULC.duchamp_not_sheltered
#print axioms DeltaMatroidULC.duchamp_not_enveloped
#print axioms DeltaMatroidULC.duchamp_twist_not_sheltered
#print axioms DeltaMatroidULC.duchamp_directSum_not_sheltered

-- Obstructions.lean: Theorem 2(a) cube-face characterization + Theorem 2(b) 10-element obstruction
#print axioms DeltaMatroidULC.signedPoly_lorentzian_of_isCubeFace
#print axioms DeltaMatroidULC.signedPoly_not_lorentzian_of_not_isCubeFace
#print axioms DeltaMatroidULC.signedPoly_lorentzian_iff_cubeFace
#print axioms DeltaMatroidULC.evenPair2_not_cubeFace
#print axioms DeltaMatroidULC.evenPair2_signedPoly_obstruction
#print axioms DeltaMatroidULC.delta10_trace_counts
#print axioms DeltaMatroidULC.delta10_indepCounts
#print axioms DeltaMatroidULC.delta10_selectedPoly_not_lorentzian
#print axioms DeltaMatroidULC.delta10_undifferentiated_hessian_obstruction
#print axioms DeltaMatroidULC.obstruction10_theorem
