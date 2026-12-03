# Exact rational comparison of the volume of a semialgebraic set projected modulo one is undecidable

No algorithm always decides how a rational number compares with the volume of a set defined by integer polynomials and projected modulo one.

## Proof

Reduce the halting predicate to the exact volume comparison. The reduction first represents halting by a polynomial test on natural-number witnesses, with a bound on the witnesses for each input. For each integer input, it constructs an integer-polynomial system in a fixed dimension. The construction encodes bounded witnesses through integer shifts in the coordinates before projecting modulo one. If a valid witness exists, the corresponding strict gap leaves a rectangle of positive measure out of the projected set, so its volume is less than one. If no witness exists, the projected set has full measure in the unit cube. The construction of the system from the input is computable. Applying a volume-comparison algorithm with threshold one would decide halting.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030004/results/mo-101044) at revision `a330f154574d82420b65a3cd814916243cf5455a`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/101044).
