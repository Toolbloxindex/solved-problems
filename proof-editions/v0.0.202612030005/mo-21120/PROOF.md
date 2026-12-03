# Existence of an integer-polynomial certificate taking values strictly between zero and one on a semialgebraic solution set is undecidable

No algorithm always decides whether an integer polynomial exists that takes values strictly between zero and one throughout a set given by integer polynomial inequalities.

## Proof

Start from a universal halting problem. Encode machine configurations and their computation edges as integer tuples, with stack operations given by semilinear relations. The proof constructs a semialgebraic system whose constraints identify a start configuration with an accepting computation through the associated graph construction. The polynomial-certificate lemmas translate the graph property into the existence of an integer polynomial that lies strictly between zero and one throughout the resulting set. Both the encoding of the input and the production of its system are computable. A decision procedure for the certificate would therefore decide the universal halting problem.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030005/results/mo-21120) at revision `a330f154574d82420b65a3cd814916243cf5455a`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/21120).
