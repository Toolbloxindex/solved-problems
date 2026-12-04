# Extending the tangent bundle of a submanifold: formal statement

[Source problem](https://mathoverflow.net/questions/249050) (2016)

For a complex manifold $X$ and a compact complex submanifold $Y$ of $X$, the problem asks, "Is it true that the tangent bundle $TY$ may be extended (as a holomorphic vector bundle) to some open neighbourhood of $Y$ in $X$?

## What the formal statement says

For every finite-dimensional Hausdorff second-countable complex manifold $X$ and every compact complex submanifold $Y\subseteq X$ with the subspace topology and holomorphically immersive inclusion, there is an open neighborhood $U$ of $Y$ carrying a holomorphic vector bundle of rank $\dim_{\mathbb C}Y$. Its pullback to $Y$ is isomorphic to $TY$ over the identity on $Y$ by a fiberwise complex-linear isomorphism that is holomorphic in both directions.

## Scope notes

Complex manifolds are Hausdorff and second countable, with finite complex dimensions in ℕ, modelled on Euclidean space ℂ (the n indices starting at zero) with the boundaryless model with corners. The submanifold has the subtype topology and its inclusion is a immersion at analytic regularity ω. Holomorphic bundle atlases use cont m diff vector bundle at the same regularity. An extension over a open subset containing $Y$ is a bundle of rank $\dim_{\mathbb C}Y$ whose pullback along the inclusion is isomorphic to tangent bundle over $Y$ by complex-linear fiber equivalences that are holomorphic in both directions.

The following material from the source is outside the formal statement. The smooth and conditional holomorphic tubular-neighbourhood constructions in the answer, the attempted coordinate construction in the comments, and the exceptional-divisor example.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-249050) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175139)

## Verification

Accepted by the official LeftToSolve checker at pin `430e492d1fe388c2d9d4b291786bfd428e786a35`. The [Lean statement](statement.lean) has SHA-256 `d0482c0613f2b729f7c14946f49469bb60c89ef155a72b433fd5cfe790d1f552`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-249050)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
