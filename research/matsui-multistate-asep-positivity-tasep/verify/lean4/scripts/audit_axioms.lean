import MatsuiMultistateASEP

open MatsuiMultistateASEP

-- Section 2 & 5 q-binomial foundations
#print axioms lemma2_1_cauchy_qbinom
#print axioms lemma2_1_subset_qbinom
#print axioms lemma2_1_alt_qbinom_zero
#print axioms lemma5_1_triangular_inversion
#print axioms lemma5_1_top_duality
#print axioms conical_expansion_of_L_top

-- Section 2 fused Temperley-Lieb generators and symmetries
#print axioms prop2_2_diamond_nested
#print axioms prop2_3_closed_form
#print axioms prop2_3_zero_col_sum
#print axioms cor2_4_q_inv_swap

-- Section 3 exact boundary formula and disproof of Matsui Conjecture 1
#print axioms theorem1a_exact_boundary
#print axioms exact_top_row_boundary
#print axioms matsui_eq35_geom_eval
#print axioms theorem1b_disproof_conj1

-- Section 4 quantum-group centralizer and exact Braid-Fusion Identity
#print axioms lemma4_1_end_uq_finrank
#print axioms lemma4_2_fusedE_column_0l
#print axioms endUq_eq_span_fusedE
#print axioms lemma4_3_single_path_braid
#print axioms theorem2_braid_fusion_identity
#print axioms heckeT_nonneg
#print axioms rectBraid_nonneg

-- Section 5 exact simplicial positivity cone and isotropic q = 1 kernel
#print axioms theorem3c_extreme_ray_braid
#print axioms theorem3_simplicial_positivity_cone
#print axioms theorem3_irredundancy
#print axioms theorem3_lower_facets_redundant
#print axioms cor5_2_q1_hypergeom_kernel

-- Section 6 exact TASEP limit, resolution of Conjecture 2, and mirror limit
#print axioms lemma6_1_valuation
#print axioms theorem4a_tasep_convergence
#print axioms theorem4b_tasep_monotone_simplex
#print axioms theorem4b_disproof_conj2_controllability
#print axioms theorem4b_disproof_conj2_unnormalized
#print axioms theorem4c_facet_convergence
#print axioms theorem4c_batch_rays_and_decomp
#print axioms cor6_2_mirror_tasep

-- Concrete non-vacuity controls and combined headline resolution
#print axioms control_l2_matsui_prop2
#print axioms control_ce_l2_half
#print axioms control_ce_l3_half
#print axioms control_l3_simplicial_cone
#print axioms control_tasep_witnesses
#print axioms matsui_conjectures_1_and_2_resolution
