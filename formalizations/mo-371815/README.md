# Homotopical characterization of manifolds: formal statement

[Source problem](https://mathoverflow.net/questions/371815) (2020)

Let $X$ be a compact metrizable topological space of covering dimension $4$. Suppose that every neighbourhood of each $x\in X$ contains a contractible open neighbourhood $U$ of $x$ for which $U\setminus\{x\}$ is homotopy equivalent to $S^3$.

## What the formal statement says

The statement formalizes the following problem. Let $X$ be a compact metrizable topological space of covering dimension $4$. Suppose that every neighbourhood of each $x\in X$ contains a contractible open neighbourhood $U$ of $x$ for which $U\setminus\{x\}$ is homotopy equivalent to $S^3$. “Is $X$ a manifold?

## Scope notes

The given topology on $X$ is compact and metrizable in the sense of compactness and metrizable space. Covering dimension at most $n\in\mathbb N$ means every finite open cover has a finite open refinement of multiplicity at most $n+1$. Dimension $4$ means at most $4$ and greater than $3$. Neighbourhoods belong to nhds x and may be nonopen. Both $U$ and its puncture have their induced topologies. Contractibility uses contractible space, and homotopy equivalence is the existence of a homotopy equiv to the unit sphere in Euclidean $\mathbb R^4$. A manifold is a topological manifold without boundary of some fixed dimension $n\in\mathbb N$, expressed by the existence of a a system of compatible local charts modelled on Euclidean $\mathbb R^n$. The compact metrizable hypotheses supply Hausdorffness and second countability.

The following material from the source is outside the formal statement. The disjoint disks problem and the comments about Bing's dogbone space and ANR homology manifolds.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175439)

## Verification

Accepted by the official LeftToSolve checker at pin `97ac413e4af3380c9240bbe7ed9db113943f4391`. The [Lean statement](statement.lean) has SHA-256 `7507b160fec0c934b2b411c822d6a57cd2bf27e4379a7f2cb0f3cdf5be8e18ae`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-371815)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
