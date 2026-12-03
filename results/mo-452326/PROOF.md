# A decidable expansion of natural-number addition with no finite axiomatization over induction

There is a decidable expansion of natural-number addition by a unary predicate whose complete theory cannot be axiomatized by a finite theory together with the full induction scheme.

## Proof

Take the expansion of addition by the unary predicate marking the factorial-block stream. The large gaps and repeated finite profiles give a computable bound on which marker data are needed for a formula with fixed resources. Evaluating within that finite data decides the complete theory. On the other hand, for any finite list of axioms, the same finite profiles can be reproduced in a model of the full induction scheme while changing a marker property expressible by a sentence outside the selected list. This preserves the finite axioms but changes the complete theory. The factorial-block expansion is therefore decidable and has no finite axiomatization over induction.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030007/results/mo-452326) at revision `265a623cd4aaaa17e6fb1dfbdce6b8438f0ad188`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/452326).
