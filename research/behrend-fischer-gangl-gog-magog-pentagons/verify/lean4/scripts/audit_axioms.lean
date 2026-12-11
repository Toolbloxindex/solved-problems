import BehrendGogMagog

/-!
# Axiom and Statement Audit for `BehrendGogMagog`

Prints the exact type signatures and Lean kernel axiom dependencies of every
exported main theorem, intermediate structural theorem, and concrete non-vacuity
control in the Behrend-Fischer-Gangl formalization.
-/

#check @BehrendGogMagog.theorem_1_1_orig_domain
#print axioms BehrendGogMagog.theorem_1_1_orig_domain

#check @BehrendGogMagog.theorem_1_1_width_domain
#print axioms BehrendGogMagog.theorem_1_1_width_domain

#check @BehrendGogMagog.theorem_1_2_determinant_identity
#print axioms BehrendGogMagog.theorem_1_2_determinant_identity

#check @BehrendGogMagog.polyPhi_mul_polyHf_eq_polyDf_mul_antisym_polyV
#print axioms BehrendGogMagog.polyPhi_mul_polyHf_eq_polyDf_mul_antisym_polyV

#check @BehrendGogMagog.gog_pentagon_eq_iterRes
#print axioms BehrendGogMagog.gog_pentagon_eq_iterRes

#check @BehrendGogMagog.magog_pentagon_eq_iterRes
#print axioms BehrendGogMagog.magog_pentagon_eq_iterRes

#check @BehrendGogMagog.card_magogPentagon_eq_sum_det
#print axioms BehrendGogMagog.card_magogPentagon_eq_sum_det

#check @BehrendGogMagog.prop_3_2_gog_averaging
#print axioms BehrendGogMagog.prop_3_2_gog_averaging

#check @BehrendGogMagog.prop_3_2_magog_averaging
#print axioms BehrendGogMagog.prop_3_2_magog_averaging

#check @BehrendGogMagog.lemma_3_1_two_var_invariance
#print axioms BehrendGogMagog.lemma_3_1_two_var_invariance

#check @BehrendGogMagog.lemma_3_3_divisibility
#print axioms BehrendGogMagog.lemma_3_3_divisibility

#check @BehrendGogMagog.littlewood_antisym_identity
#print axioms BehrendGogMagog.littlewood_antisym_identity

#check @BehrendGogMagog.zeilberger_sublemma_1_5
#print axioms BehrendGogMagog.zeilberger_sublemma_1_5

#check @BehrendGogMagog.lemma_4_1_omega_deg
#print axioms BehrendGogMagog.lemma_4_1_omega_deg

#check @BehrendGogMagog.control_widthDomain_3_1_1
#print axioms BehrendGogMagog.control_widthDomain_3_1_1

#check @BehrendGogMagog.control_origDomain_3_1_2
#print axioms BehrendGogMagog.control_origDomain_3_1_2

#check @BehrendGogMagog.control_card_gog_3_1_2
#print axioms BehrendGogMagog.control_card_gog_3_1_2

#check @BehrendGogMagog.control_card_magog_3_1_1
#print axioms BehrendGogMagog.control_card_magog_3_1_1

#check @BehrendGogMagog.control_theorem_1_1_at_3_1_1
#print axioms BehrendGogMagog.control_theorem_1_1_at_3_1_1
