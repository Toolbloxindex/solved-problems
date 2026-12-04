# Does equality of the operator norm and the cb norm for every bimodule map over a C*-subalgebra imply that the subalgebra is matricially norming?: formal statement

[Source problem](https://mathoverflow.net/questions/15775) (2010)

Let a unital C*-subalgebra $\mathcal{C}$ of $\mathcal{B}$ have the property that for every unital C*-algebra $\mathcal{A}$ containing $\mathcal{C}$ and every $\mathcal{C}$-bimodule map $\phi : \mathcal{A} \to \mathcal{B}$, the operator norm and the cb norm of $\phi$ coincide. “Does it follow that $\mathcal{C}$ is matricially norming for $\mathcal{B}$?

## What the formal statement says

Let $C$ be a closed unital *-subalgebra of a unital complex C*-algebra $B$. Suppose that for every unital complex C*-algebra $A$ and every injective unital complex *-homomorphism $C\to A$, each complex-linear $C$-bimodule map $A\to B$ has operator norm equal to the supremum of the operator norms of its entrywise matrix amplifications, allowing infinite norms. Then for every square matrix $M$ over $B$, its C*-matrix norm is the supremum of $\|xMy\|$ over rows $x$ and columns $y$ over $C$ with $\|xx^*\|\le 1$ and $\|y^*y\|\le 1$.

## Scope notes

Algebras are complex, unital c star algebras in a common arbitrary universe. The subalgebra of $\mathcal{B}$ is a closed star subalgebra, with the inherited unit and norm. Its inclusion into $\mathcal{A}$ is an injective unital complex star algebra homomorphism. Bimodule maps are complex linear and intertwine left and right multiplication through these inclusions. Matrix sizes are natural numbers, with the n indices starting at zero relabelling the source's indices and the size-zero matrix contributing zero. Square matrices carry c star matrix norm, using the canonical spectral orders. Amplification acts entrywise. Operator norms are suprema on closed unit balls in the extended nonnegative reals, and the cb norm is their supremum over matrix sizes. Unbounded maps have both norms infinite, so quantifying over all linear maps also covers the usual bounded-map formulation. The row and column constraints use the ambient C*-norm, and their contraction supremum is taken in the extended nonnegative reals.

The following material from the source is outside the formal statement. The converse, the scalar-subalgebra examples and remarks, the cited results, and the withdrawn answer's argument for the converse.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175121)

## Verification

Accepted by the official LeftToSolve checker at pin `c9727c1bf1211e8cb28bf56de308c409ae6eaf4c`. The [Lean statement](statement.lean) has SHA-256 `0d7cfba7d61017efb25a035bdd33a27c6f2a136af8ce645ddbe798e720a03344`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-15775)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
