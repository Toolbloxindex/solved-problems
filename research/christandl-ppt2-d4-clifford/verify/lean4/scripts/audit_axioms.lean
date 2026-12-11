import ChristandlPPT2

open ChristandlPPT2

-- Core Clifford-sp(2) algebra and exact composition identity
#check @basis16_gram
#print axioms basis16_gram

#check @mat4_clifford_sp2_expand
#print axioms mat4_clifford_sp2_expand

#check @mem_spinFactor_iff_tau_eq
#print axioms mem_spinFactor_iff_tau_eq

#check @mem_sp2Compl_iff_tau_eq_neg
#print axioms mem_sp2Compl_iff_tau_eq_neg

#check @choi_compose_clifford_sp2
#print axioms choi_compose_clifford_sp2

-- Lemma 1: Singular-marginal Clifford matrix-ball inequality
#check @lemma1_clifford_ball
#print axioms lemma1_clifford_ball

#check @ppt_SF_le_F0
#print axioms ppt_SF_le_F0

#check @ppt_SG_le_G0
#print axioms ppt_SG_le_G0

-- Lemma 2: Master operator-ball separability criterion, Kadison-Schwarz, and sharpness
#check @kadison_schwarz
#print axioms kadison_schwarz

#check @isCompact_traceOneSep
#print axioms isCompact_traceOneSep

#check @isClosed_sepSet
#print axioms isClosed_sepSet

#check @isSeparable_iff_blockPositive
#print axioms isSeparable_iff_blockPositive

#check @lemma2_operator_ball
#print axioms lemma2_operator_ball

#check @traceless_ortho_basis_completeness
#print axioms traceless_ortho_basis_completeness

#check @prop_werner_sharpness
#print axioms prop_werner_sharpness

#check @prop_clifford_ball_separation
#print axioms prop_clifford_ball_separation

-- Theorem A, Theorem B, Corollary GL_15, Rank-1-Output Obstruction, Theorem C
#check @theoremA_case1
#print axioms theoremA_case1

#check @theoremA_case2
#print axioms theoremA_case2

#check @theoremA_one_sided_spin_factor
#print axioms theoremA_one_sided_spin_factor

#check @theoremA_self_compose
#print axioms theoremA_self_compose

#check @corollary_gl15
#print axioms corollary_gl15

#check @theoremB_cs
#print axioms theoremB_cs

#check @theoremB_mu
#print axioms theoremB_mu

#check @prop_blindspot_pure_norms
#print axioms prop_blindspot_pure_norms

#check @prop_blindspot_rank1_output
#print axioms prop_blindspot_rank1_output

#check @prop_blindspot_dephasing
#print axioms prop_blindspot_dephasing

#check @theoremC_low_birank_and_local_rank3
#print axioms theoremC_low_birank_and_local_rank3

-- Theorem D and Corollary 4.1
#check @theoremD_reduction_ball
#print axioms theoremD_reduction_ball

#check @corollary_qubit_wire_ppt2
#print axioms corollary_qubit_wire_ppt2

#check @corollary_d4_total_bound_left
#print axioms corollary_d4_total_bound_left

#check @corollary_d4_total_bound_right
#print axioms corollary_d4_total_bound_right

-- Theorem E: Theorem A+ and dual Theorem A'
#check @theoremE_part1_Aplus_left
#print axioms theoremE_part1_Aplus_left

#check @theoremE_part1_Aplus_right
#print axioms theoremE_part1_Aplus_right

#check @theoremE_part1_scalar
#print axioms theoremE_part1_scalar

#check @theoremE_part2_Aprime
#print axioms theoremE_part2_Aprime

-- Theorem F: Cartan-deflated operator-ball criterion and Horodecki_Pbit_R8^2
#check @theoremF_part1_cartan_deflation
#print axioms theoremF_part1_cartan_deflation

#check @theoremF_part2_horodecki_pbit_sq
#print axioms theoremF_part2_horodecki_pbit_sq

-- Theorem G: Universal Breuer-Hall CP/PPT and witness no-go
#check @theoremG_part1_cp_ppt
#print axioms theoremG_part1_cp_ppt

#check @theoremG_part2_witness_nogo
#print axioms theoremG_part2_witness_nogo

-- Theorem H: Nonlinear sp(2) separability bound, exact Gaussian-integer witness, and Example ex:bt22
#check @theoremH_part1_separable_bound
#print axioms theoremH_part1_separable_bound

#check @theoremH_part1_sharp
#print axioms theoremH_part1_sharp

#check @posDef_of_strictL1DiagDom
#print axioms posDef_of_strictL1DiagDom

#check @posDef_of_int_cholesky16
#print axioms posDef_of_int_cholesky16

#check @cIntBiMat_posDef
#print axioms cIntBiMat_posDef

#check @cIntBiMat_TB_posDef
#print axioms cIntBiMat_TB_posDef

#check @cIntBiMat_trace
#print axioms cIntBiMat_trace

#check @cIntBiMat_violates_sp2_bound
#print axioms cIntBiMat_violates_sp2_bound

#check @cIntBiMat_not_separable
#print axioms cIntBiMat_not_separable

#check @cIntBiMat_escapes_BH
#print axioms cIntBiMat_escapes_BH

#check @cIntBiMat_escapes_CCNR
#print axioms cIntBiMat_escapes_CCNR

#check @cIntBiMat_escapes_CMC
#print axioms cIntBiMat_escapes_CMC

#check @theoremH_part2_witness
#print axioms theoremH_part2_witness

#check @example_bt22_falsification
#print axioms example_bt22_falsification
