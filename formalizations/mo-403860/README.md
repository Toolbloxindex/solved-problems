# Sum of number of perfect matchings and a constant constuction: formal statement

[Source problem](https://mathoverflow.net/questions/403860) (2021)

Is there a graph construction from $G_1$ to get a bipartite graph with perfect matching count $P_1+1$ in polynomial time without knowing $P_1$?” Here $P_1$ is the perfect matching count of the input bipartite graph $G_1$.

## What the formal statement says

There exists one function from finite bipartite graphs to finite bipartite graphs that a deterministic Turing machine computes using only the input graph's encoding, in time polynomial in its length. For every input graph, the output has exactly one more perfect matching.

## Scope notes

Graphs are finite, undirected, and simple, with vertices labelled from $0$ to $n-1$ for a natural number $n$. The empty graph is allowed. bipartiteness predicate applies to the underlying simple graph. The machine reads and writes a bit list consisting of $n$ ones, a zero delimiter, and the upper-triangular adjacency bits in lexicographic order of vertex pairs $i<j$. polynomial-time TM2 notion measures time in steps as a polynomial in the input bit length. A perfect matching is a spanning matching subgraph, and its count is the natural cardinality of the type of these subgraphs, with the empty matching counted on zero vertices.

The following material from the source is outside the formal statement. The introductory identity multiplying the two perfect matching counts under disjoint union.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `3e76d417c9f939fd63e52ddfcbe03eb427fdcda4`. The [Lean statement](statement.lean) has SHA-256 `69a1234d7939a89326a6cec563ac2043743ddd0e452b86e9a507367c093e8540`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-403860)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
