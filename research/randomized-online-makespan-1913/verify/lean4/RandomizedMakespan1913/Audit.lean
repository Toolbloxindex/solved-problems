import RandomizedMakespan1913

/-!
# Axiom Audit for `RandomizedMakespan1913`

Verifies that every main theorem, corollary, core lemma, and pure-kernel certificate
depends exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`
with zero extra axioms.
-/

#print axioms RandomizedMakespan1913.thm_upper_1913
#print axioms RandomizedMakespan1913.alg1913_competitive
#print axioms RandomizedMakespan1913.lem_reduce
#print axioms RandomizedMakespan1913.lem_start_unified
#print axioms RandomizedMakespan1913.lem_capB
#print axioms RandomizedMakespan1913.lem_B_start_extra
#print axioms RandomizedMakespan1913.assertion1_minA_lt_X
#print axioms RandomizedMakespan1913.assertion2_no_joint_min
#print axioms RandomizedMakespan1913.thm_lower_158337
#print axioms RandomizedMakespan1913.lb_yao_ratio_bound
#print axioms RandomizedMakespan1913.cor_asymptotic_bounds
#print axioms RandomizedMakespan1913.Cert.allOuterEntries_valid
#print axioms RandomizedMakespan1913.Cert.allOuterEntries_covers
#print axioms RandomizedMakespan1913.Cert.checkATerminal_ok
