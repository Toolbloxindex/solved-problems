import SantaClaus134

/-!
# Independent Axiom Audit for `SantaClaus134`

Verifies that every main theorem, topological lemma, stopping lemma, structural lemma,
and Farkas optimality certificate depends only on Lean's standard foundational axioms
(`[propext, Classical.choice, Quot.sound]`), with no custom or compiler-trust axioms.
-/

-- Master summary theorem
#print axioms SantaClaus134.santa_claus_13_4_master

-- Main Theorem 1 (`thm:main`)
#print axioms SantaClaus134.santa_claus_clp_gap_13_4
#print axioms SantaClaus134.hasIntegralAllocation_normalized
#print axioms SantaClaus134.eta_ge_card_normalized

-- Section 2: Self-contained topological and homological toolkit
#print axioms SantaClaus134.topological_transversal
#print axioms SantaClaus134.meshulam_edge_ineq
#print axioms SantaClaus134.weighted_incidence_bound

-- Sections 3 and 4: Fat-clique reduction, phase execution, stopping lemmas, and (P1)-(P3)
#print axioms SantaClaus134.fat_clique_reduction
#print axioms SantaClaus134.run_phase
#print axioms SantaClaus134.first_stopping_lemma
#print axioms SantaClaus134.second_stopping_lemma
#print axioms SantaClaus134.phaseC_P1_adj
#print axioms SantaClaus134.phaseC_P1_same_player
#print axioms SantaClaus134.phaseC_P2
#print axioms SantaClaus134.phaseC_P3

-- Section 5: Product Lemma and Residual Value Bound
#print axioms SantaClaus134.product_lemma
#print axioms SantaClaus134.residual_value_bound

-- Section 7: Six-row Farkas LP optimality and gap-2 witness
#print axioms SantaClaus134.six_row_lp_lower_bound
#print axioms SantaClaus134.six_row_lp_tight_attainment
#print axioms SantaClaus134.six_row_lp_optimal
#print axioms SantaClaus134.gap2_clp_feasible
#print axioms SantaClaus134.gap2_integral_le_one
#print axioms SantaClaus134.gap2_integral_one
