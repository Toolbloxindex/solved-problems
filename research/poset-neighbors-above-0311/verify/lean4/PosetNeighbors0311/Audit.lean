import PosetNeighbors0311

/-!
# Axiom Audit for `PosetNeighbors0311`

Prints the exact axiom footprint of every main theorem and core supporting lemma in the
formalization of "A Strict 311/1000 Balance Bound for Neighbors in Expected Rank Order".
Every declaration must depend exclusively on standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

-- Main Theorems (Theorem 1 and Theorem 2)
#print axioms PosetNeighbors0311.thm_neighbor_gt_311
#print axioms PosetNeighbors0311.thm_exact_one_third_classes
#print axioms PosetNeighbors0311.thm_width_two_ge_third
#print axioms PosetNeighbors0311.thm_height_le_two_ge_third
#print axioms PosetNeighbors0311.thm_size_le_nine_ge_third
#print axioms PosetNeighbors0311.thm_sharpness_one_third

-- Core Poset & Geometry Pillars (Kahn-Saks, Alexandrov-Fenchel, Marked Insertion, Exponential Spacing)
#print axioms PosetNeighbors0311.AlexandrovFenchel.SimpleSpec.mixedVol_logConcave
#print axioms PosetNeighbors0311.KahnSaks.lem_kahn_saks_logconcave
#print axioms PosetNeighbors0311.KahnSaks.lem_kahn_saks_no_internal_zeros
#print axioms PosetNeighbors0311.diffCDF_le_exp
#print axioms PosetNeighbors0311.expRank_sub_ge_ell_log
#print axioms PosetNeighbors0311.lem_deletion_min
#print axioms PosetNeighbors0311.lem_deletion_max
#print axioms PosetNeighbors0311.lem_marked_insertion

-- Gap, Displacement, and Delayed-Gap Propositions
#print axioms PosetNeighbors0311.lem_wait_ineq
#print axioms PosetNeighbors0311.incomp_gap_ge_789
#print axioms PosetNeighbors0311.incomp_gap_ge_two_thirds
#print axioms PosetNeighbors0311.prop_gap_spacing
#print axioms PosetNeighbors0311.prop_gap_wait
#print axioms PosetNeighbors0311.prop_disp
#print axioms PosetNeighbors0311.prop_disp_lt_975
#print axioms PosetNeighbors0311.lem_delayed_B_zero
#print axioms PosetNeighbors0311.lem_delayed_B_097
#print axioms PosetNeighbors0311.lem_delayed_B_150
#print axioms PosetNeighbors0311.lem_delayed_min_nonmin
#print axioms PosetNeighbors0311.lem_delayed_next
#print axioms PosetNeighbors0311.lem_min_jump_third

-- Multivariate Binomial-Orthant Prefix Engine & Small-Poset Verifier Soundness
#print axioms PosetNeighbors0311.fiber_sum_extScore
#print axioms PosetNeighbors0311.prefix_cert_x
#print axioms PosetNeighbors0311.prefix_cert_m
#print axioms PosetNeighbors0311.prefix_cert_h4
#print axioms PosetNeighbors0311.prefix_cert_h6
#print axioms PosetNeighbors0311.prefix_cert_b
#print axioms PosetNeighbors0311.prefix_cert_d
#print axioms PosetNeighbors0311.checkSmallTree_root_sound
