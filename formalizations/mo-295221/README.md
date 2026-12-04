# Holomorphic vector fields and derivations: formal statement

[Source problem](https://mathoverflow.net/questions/295221) (2018)

For a complex manifold $M$ and a domain $U$ in $M$, the problem is: Is every derivation of the complex algebra of holomorphic functions $\mathcal{O}(U)$ induced by a holomorphic vector field defined on $U$?

## What the formal statement says

For any nonempty connected open subset $U$ of a finite-dimensional Hausdorff second-countable complex manifold, each $\mathbb C$-linear derivation $D$ of the holomorphic function algebra $\mathcal O(U)$ into itself is induced by a holomorphic tangent vector field $X$ on $U$. The same field satisfies $(Df)(x)=df_x(X_x)$ for every $f\in\mathcal O(U)$ and every $x\in U$.

## Scope notes

The manifold is Hausdorff and second countable, with analytic charts over the complex vector space the ℂ-valued tuples of length n for a finite dimension n : ℕ. A domain is a nonempty connected open subset, possibly all of the ambient manifold, with the inherited charts. Holomorphic functions and holomorphic sections of the tangent bundle use manifold analyticity regularity ω. The derivations are algebraic ℂ-linear derivations of the pointwise function algebra into itself. A vector field induces a derivation when the value on each function at each point is the manifold derivative of that function applied to the field at the point.

The following material from the source is outside the formal statement. The author's suggestion concerning Stein manifolds and Cartan's theorem B.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-295221) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175175)

## Verification

Accepted by the official LeftToSolve checker at pin `b10a63a7500f69a79957016d405bc5277a18fad8`. The [Lean statement](statement.lean) has SHA-256 `dbcb3789ffad1f85116294d5a29e060ea9f8a5a4ba4c5f1c033ecdfc9279ebb3`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-295221)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
