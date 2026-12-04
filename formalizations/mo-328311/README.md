# A closed point in the closure of any point in the closure of any point of an irreducible scheme: formal statement

[Source problem](https://mathoverflow.net/questions/328311) (2019)

The problem asks for an irreducible scheme for each nonnegative integer $n$. "Given a non-negative integer $n$, is it possible that there is a closed point in the closure of any point of codimension$\leq n$ but there is a point of codimension $n+1$ that has no closed points in its closure?

## What the formal statement says

For every $n\in\mathbb N$, there exists a nonempty irreducible scheme $X$ in which each point of codimension at most $n$ has a closed specialization, while some point of codimension exactly $n+1$ has none. Codimension is the supremum of the numbers of strict inclusions in chains of irreducible closed subsets starting with the point’s closure, and a closed specialization is a point in that closure whose singleton is closed in $X$.

## Scope notes

The cutoff $n$ is in ℕ. The scheme is a Scheme in universe u. Its underlying topological space is irreducible and nonempty by irreducible space. A point's codimension is the coheight of its singleton closure in the inclusion order on irreducible closeds. This is the supremum of lengths of strict chains starting at the closure, measured by the number of strict inclusions, and takes values in ℕ∞. The finite codimension bounds are cast from ℕ. A point is closed when its singleton is closed in the whole scheme, and membership in closure describes specialization. The closed point may depend on the point whose closure is being considered.

The following material from the source is outside the formal statement. The introductory observations about point closures and the generic point, the consequences for quasi-compactness and Krull dimension, the postscript's quasi-compactness problem, and the earlier formulation discussed in the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-328311) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175122)

## Verification

Accepted by the official LeftToSolve checker at pin `c9727c1bf1211e8cb28bf56de308c409ae6eaf4c`. The [Lean statement](statement.lean) has SHA-256 `5830169a4a97733e3d17a0b5e80209450b31e67a0901ef3ae5d276fbb13746b3`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-328311)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
