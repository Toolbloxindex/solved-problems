# Extension of a vector field to an orthonormal frame for a flat metric: formal statement

[Source problem](https://mathoverflow.net/questions/278166) (2017)

Given an open subset of the plane and a smooth nowhere-vanishing vector field on it, the problem asks, “Is there a non vanishing vector field $Y$ on $U$ such that the pair $\{X,Y \}$ plays the role of an orthonormal frame for a flat Riemannian metric on $U$?

## What the formal statement says

For every open set $U\subseteq\mathbb R^2$ and every smooth nowhere-zero vector field $X$ on $U$, there are a smooth nowhere-zero field $Y$ and a smooth Riemannian metric $g$ on all of $U$ for which $X$ and $Y$ have unit length and are orthogonal at every point. Each point of $U$ has an open neighborhood where $g$ is the pullback of the Euclidean metric by a smooth diffeomorphism onto an open subset of the plane.

## Scope notes

The plane is real Euclidean space indexed by the 2 indices starting at zero. Its standard tangent trivialization identifies a vector field with a plane-valued map. Fields and metric coefficients are written as ambient maps with smoothness and all other conditions restricted to the given open set. Smooth means cont diff on ℝ ∞. The metric is a smooth field of symmetric positive-definite continuous bilinear forms. Flatness means that every point has an open neighborhood on which the metric is the pullback of the Euclidean inner product by a smooth diffeomorphism onto an open subset of the plane, using open partial homeomorph and fderiv. The frame conditions are the two unit-length equations and the orthogonality equation with respect to that metric. The open set may be empty or disconnected, and the metric and fields are defined throughout it.

The following material from the source is outside the formal statement. The simply connected special case as a separate assertion, the unit-length reformulation, conformal rescaling and the upper-half-plane example, local flow boxes and the proposed gluing construction, or the comments about completeness and geodesic curves.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-278166) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174299)

## Verification

Accepted by the official LeftToSolve checker at pin `ed965d4de432bc33aef11de5ddfc5a2fa1ec2206`. The [Lean statement](statement.lean) has SHA-256 `9929a6b5ee9224192510e1947c582342cd4e61e111d67a1ffa8adc92bd18b61f`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-278166)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
