import WoodallStrictQuarter

/-!
# Axiom Audit for `WoodallStrictQuarter`

Verifies that every public theorem, proposition, corollary, and core lemma across
all four theorems of `woodall-strict-quarter-bound` (Zenodo 10.5281/zenodo.25402610)
depends exclusively on the standard Lean 4 kernel axioms
`[propext, Classical.choice, Quot.sound]`.
-/

-- Section 2: Base case and local interface reductions
#print axioms WoodallStrictQuarter.Digraph.exists_strong_orientation_of_two_ec
#print axioms WoodallStrictQuarter.Digraph.packsDijoins_two_of_dicut_ge_two
#print axioms WoodallStrictQuarter.Digraph.lem_base_two
#print axioms WoodallStrictQuarter.lem_mixed2_level_identity
#print axioms WoodallStrictQuarter.lem_mixed2_contraction
#print axioms WoodallStrictQuarter.lem_minimal_three_shore
#print axioms WoodallStrictQuarter.lem_asymmetric_extension
#print axioms WoodallStrictQuarter.lem_local_contract

-- Section 3: Multi-root spanning forests, splitting, and row structure
#print axioms WoodallStrictQuarter.Digraph.lem_multi_root_forests
#print axioms WoodallStrictQuarter.Digraph.lem_multi_root_in_forests
#print axioms WoodallStrictQuarter.Digraph.lem_split_to_coloring
#print axioms WoodallStrictQuarter.Digraph.packsDijoins_of_single_root_split
#print axioms WoodallStrictQuarter.Digraph.hakimi_orientation
#print axioms WoodallStrictQuarter.Digraph.thm_tutte_nash_williams
#print axioms WoodallStrictQuarter.lem_local_split_to_asymColoring
#print axioms WoodallStrictQuarter.prop_row_facts

-- Section 4: Separation, truncated uncrossing, and spanning-tree rounding
#print axioms WoodallStrictQuarter.lem_reserve_nonstrict_sep
#print axioms WoodallStrictQuarter.lem_strict_separation
#print axioms WoodallStrictQuarter.lem_truncated_uncrossing
#print axioms WoodallStrictQuarter.lift_nat_to_real_support
#print axioms WoodallStrictQuarter.cauchy_binet_weighted
#print axioms WoodallStrictQuarter.det_laplacian_eq_sum_trees
#print axioms WoodallStrictQuarter.exists_effective_resistance_weights
#print axioms WoodallStrictQuarter.exists_integral_div_approx_eps
#print axioms WoodallStrictQuarter.exists_integral_div_approx
#print axioms WoodallStrictQuarter.lem_cycle_rounding
#print axioms WoodallStrictQuarter.lem_rounding_real
#print axioms WoodallStrictQuarter.lem_rounding

-- Section 5: Charging argument and Theorem 1 (strict quarter bound)
#print axioms WoodallStrictQuarter.treeReserve_nat_eq_kruskal
#print axioms WoodallStrictQuarter.lem_red_simultaneous_removal
#print axioms WoodallStrictQuarter.lem_blue_simultaneous_removal
#print axioms WoodallStrictQuarter.lem_chain_identity_red
#print axioms WoodallStrictQuarter.lem_chain_identity_blue
#print axioms WoodallStrictQuarter.lem_disjoint_slot_budget
#print axioms WoodallStrictQuarter.lem_local_charging_nat
#print axioms WoodallStrictQuarter.thm_local_asymColoring
#print axioms WoodallStrictQuarter.lem_global_charging_nat
#print axioms WoodallStrictQuarter.lem_global_no_nontriv_3cut
#print axioms WoodallStrictQuarter.thm_packs_of_dicut_ge_four_pred
#print axioms WoodallStrictQuarter.thm_strict_quarter
#print axioms WoodallStrictQuarter.cor_tau8_nu3
#print axioms WoodallStrictQuarter.cor_tau12_nu4
#print axioms WoodallStrictQuarter.cor_tau16_nu5

-- Section 6: Unimodularity, Theorem 2, and Corollary 2.1
#print axioms WoodallStrictQuarter.lem_unimodular_vertex
#print axioms WoodallStrictQuarter.thm_tree_peeling
#print axioms WoodallStrictQuarter.thm_local_w2
#print axioms WoodallStrictQuarter.thm_mixed_is_w2plus
#print axioms WoodallStrictQuarter.thm_Ds_family
#print axioms WoodallStrictQuarter.cor_two_trees_nu3
#print axioms WoodallStrictQuarter.cor_2s_edge_connected
#print axioms WoodallStrictQuarter.cor_4ec_nu3
#print axioms WoodallStrictQuarter.cor_6ec_nu4
#print axioms WoodallStrictQuarter.cor_at_most_five_3shores

-- Section 7: Theorem 3 (strength and d-edge-connected bounds)
#print axioms WoodallStrictQuarter.thm_strength_bound
#print axioms WoodallStrictQuarter.thm_d_edge_connected_bound
#print axioms WoodallStrictQuarter.cor_5_ec
#print axioms WoodallStrictQuarter.cor_6_ec

-- Section 8: Theorem 4 (vertex-parity realization, circular-flow barrier, D_234)
#print axioms WoodallStrictQuarter.exists_reorient_divergence_eq
#print axioms WoodallStrictQuarter.thm_vertex_parity_realization
#print axioms WoodallStrictQuarter.lem_hoffman_circular_flow
#print axioms WoodallStrictQuarter.thm_circular_flow_barrier
#print axioms WoodallStrictQuarter.thm_tau7_barrier_D234
