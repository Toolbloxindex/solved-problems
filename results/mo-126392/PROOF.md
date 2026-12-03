# Recursive presentability of outer automorphism group

A finitely generated recursively presented group can have an outer automorphism group with no recursive presentation.

## Proof

Construct a shift group on five generators with relators indexed by recursively enumerable sets. The relators encode two disjoint recursively inseparable sets in how shifted generators commute; the resulting group has a recursive presentation. The proof builds explicit outer automorphisms and computes the products of test words in their classes. Their relations include the required instances from the first set and exclude all instances from the second. An enumerable presentation of the outer automorphism group would allow the corresponding test-word equalities to be enumerated, giving an enumerable separator of the two sets. The encoded opposite requirements contradict recursive inseparability.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030007/results/mo-126392) at revision `ecdbbc903022e09897d8cc86d66d3b94aecd89f7`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/126392).
