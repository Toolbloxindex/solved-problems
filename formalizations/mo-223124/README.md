# Cofiltered diagram of path-connected spaces with empty homotopy limit?: formal statement

[Source problem](https://mathoverflow.net/questions/223124) (2015)

Is it possible to have a filtered category $J$, a functor $F: J^\mathrm{op} \to \mathrm{Spaces}$ such that $F(i)$ is path connected for all $i$ and such that $\mathrm{holim} F = \emptyset$? The claim is that such a diagram exists.

## What the formal statement says

There is a diagram $F$ of nonempty path-connected topological spaces and continuous maps indexed by a small, nonempty cofiltered category $I$, whose Bousfield–Kan homotopy limit has no vertices. That is, there is no family of simplicial maps from the nerves of the slices $I/i$ to the singular complexes of $F(i)$ compatible with postcomposition along every arrow of $I$.

## Scope notes

The small indexing category is bundled as Cat, with objects, morphisms and the underlying types of the spaces in a common universe. filtered requires a nonempty index category. the category of topological spaces supplies topological spaces and continuous maps, and path connected space requires each space to be nonempty and every pair of points to be joined by a path. For a diagram indexed by $I = J^\mathrm{op}$, the vertices of the Bousfield–Kan homotopy limit are the natural families of simplicial maps from the nerve of each slice $I/i$ to the singular complex of $F(i)$. supplies Over, map, nerve functor and to s set for this construction. empty of the vertex type expresses emptiness of the homotopy limit.

The following material from the source is outside the formal statement. The countable-index observation and the proposed construction in the problem comment.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-223124) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174519)

## Verification

Accepted by the official LeftToSolve checker at pin `0c1bcb2cf8848ecc820a43bae28442aeddf83f59`. The [Lean statement](statement.lean) has SHA-256 `edcd7afe41ed0c1158b3531bccafd3232462dfc2847901aa1b18763e5450e0d6`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-223124)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
