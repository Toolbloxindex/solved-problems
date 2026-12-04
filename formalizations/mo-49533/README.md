# Mapping cylinders of fibrations: formal statement

[Source problem](https://mathoverflow.net/questions/49533) (2010)

If $p: E\to B$ is a fibration, is the map $q:M_p \to B$ from the mapping cylinder of $p$ also a fibration?

## What the formal statement says

For every Hurewicz fibration $p:E→B$ of topological spaces, form its mapping cylinder by identifying $(e,1)$ with $p(e)$ in the disjoint union of $E×[0,1]$ and $B$, and give it the quotient topology. The map that sends the class of $(e,t)$ to $p(e)$ and fixes $B$ is a Hurewicz fibration, so it is continuous and lifts every homotopy from a topological test space with any prescribed compatible initial lift.

## Scope notes

Spaces are arbitrary topological spaces. A fibration is a continuous map with the Hurewicz homotopy lifting property. The common universe for the spaces also contains the universal test space of compatible total-space points and base paths. Homotopies are continuous maps on the product with the real unit interval I, starting at 0. The ordinary mapping cylinder has the quotient topology of (E × I) ⊕ B with (e, 1) identified with p e in B. Its points are represented by B and the pairs (e, t) with t ≠ 1. The projection is the identity on B and sends each remaining pair to p e.

The following material from the source is outside the formal statement. The trivial and locally trivial cases, the separate compactly generated problem, the join-induced modification of the topology and its fibration property, and the comments on quotient uniformity.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-49533) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174641)

## Verification

Accepted by the official LeftToSolve checker at pin `e26322f602db05ee63eb5fc67dc7343af1391b23`. The [Lean statement](statement.lean) has SHA-256 `e542ae69673dde2fc3afa7d0d116da01f687659b57f63c4f655d121f30adaf06`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-49533)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
