import AlFranSimpsonTuffley

/-!
# Axiom Audit Script for `AlFranSimpsonTuffley`

Checks `#print axioms` on every major exported theorem and concrete non-vacuity
example in the formalization of Al Fran, Simpson & Tuffley (2019), Conjecture 8.1.
Expected axioms: only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

-- Main theorems (Al Fran, Simpson & Tuffley, 2019, Conjecture 8.1)
#print axioms AlFranSimpsonTuffley.conjecture_8_1
#print axioms AlFranSimpsonTuffley.conjecture_8_1_iff_unsatIrreducible
#print axioms AlFranSimpsonTuffley.edgeSlideGraphConnected_of_irreducible
#print axioms AlFranSimpsonTuffley.edgeSlideGraphConnected_of_unsatIrreducible

-- Core definitions, signature characterization, and necessity direction
#print axioms AlFranSimpsonTuffley.isIrreducible_or_quasi_iff
#print axioms AlFranSimpsonTuffley.isSignature_iff
#print axioms AlFranSimpsonTuffley.isIrreducible_iff
#print axioms AlFranSimpsonTuffley.exists_upright_slideReachable
#print axioms AlFranSimpsonTuffley.exists_upright_preserving_face
#print axioms AlFranSimpsonTuffley.edgeSlideGraphConnected_iff_of_saturated
#print axioms AlFranSimpsonTuffley.not_edgeSlideGraphConnected_of_reducible_unsat
#print axioms AlFranSimpsonTuffley.not_edgeSlideGraphConnected_of_not_unsatIrreducible

-- Moves, forest slides, exchanges, water-filling, and sliding tiles
#print axioms AlFranSimpsonTuffley.slideReachable_replaceLowerTree
#print axioms AlFranSimpsonTuffley.forest_slide_upper
#print axioms AlFranSimpsonTuffley.tile_slide_lift
#print axioms AlFranSimpsonTuffley.tile_reachable_lift
#print axioms AlFranSimpsonTuffley.exchange_of_cut_and_split
#print axioms AlFranSimpsonTuffley.tiles_connected_of_gap_ge_three
#print axioms AlFranSimpsonTuffley.exists_water_splitting_signature
#print axioms AlFranSimpsonTuffley.slideReachable_of_same_split_and_tileReachable
#print axioms AlFranSimpsonTuffley.basin_class_connected
#print axioms AlFranSimpsonTuffley.basin_class_connected_dim4

-- ReachSplit, HalfOne, and AST19 Theorem 8.2
#print axioms AlFranSimpsonTuffley.exchange_any_pair_of_irreducible
#print axioms AlFranSimpsonTuffley.reach_water_split_of_irreducible
#print axioms AlFranSimpsonTuffley.vacancy_descent_step
#print axioms AlFranSimpsonTuffley.lift_subcube_slideReachable
#print axioms AlFranSimpsonTuffley.exchange_of_reducible_split
#print axioms AlFranSimpsonTuffley.reach_irreducible_lower_face
#print axioms AlFranSimpsonTuffley.ast19_theorem_8_2

-- Small-dimension base cases
#print axioms AlFranSimpsonTuffley.connected_dim_1
#print axioms AlFranSimpsonTuffley.no_irreducible_dim_2
#print axioms AlFranSimpsonTuffley.connected_dim_3
#print axioms AlFranSimpsonTuffley.connected_dim_4

-- Concrete verified non-vacuity examples (n = 2, 3, 4, 5)
#print axioms AlFranSimpsonTuffley.example_dim2_quasi
#print axioms AlFranSimpsonTuffley.example_dim3_irred
#print axioms AlFranSimpsonTuffley.example_dim3_quasi
#print axioms AlFranSimpsonTuffley.example_dim4_irred
#print axioms AlFranSimpsonTuffley.example_dim4_reducible_disc
#print axioms AlFranSimpsonTuffley.example_dim5_irred
#print axioms AlFranSimpsonTuffley.example_dim5_reducible_disc
