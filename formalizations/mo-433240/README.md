# $C^1$ isometries of pseudo-Riemannian metrics are smooth?: formal statement

[Source problem](https://mathoverflow.net/questions/433240) (2022)

The problem asks whether a $C^1$ self-isometry of a smooth pseudo-Riemannian metric on a closed manifold is smooth. “For a $C^\infty$ pseudo-Riemmanian metric $g$ on a closed manifold $M$, is there any reason to expect that a $C^1$ isometry, i.e., a $C^1$ diffeomorphism $f:M \to M$ such that $g_{f(p)}(Df(v), Df(w)) = g_p(v, w)$ for all $p \in M$ and $v, w \in T_p M$, should have higher regularity, for example $C^\infty$?

## What the formal statement says

The statement asserts that a $C^1$ self-isometry of a smooth pseudo-Riemannian metric on a closed manifold is smooth. “For a $C^\infty$ pseudo-Riemmanian metric $g$ on a closed manifold $M$, There is any reason to expect that a $C^1$ isometry, i.e., a $C^1$ diffeomorphism $f:M \to M$ such that $g_{f(p)}(Df(v), Df(w)) = g_p(v, w)$ for all $p \in M$ and $v, w \in T_p M$, should have higher regularity, for example $C^\infty$.

## Scope notes

The dimension ranges over the natural numbers. The manifold is real, Hausdorff, second countable and compact, with smooth charts modeled on the whole Euclidean space of that dimension, so it has no boundary. A metric is a smooth section of the bundle of real bilinear forms on the tangent spaces. Each form is symmetric and nondegenerate. The signature may be arbitrary and is locally constant. order-one Diffeomorph requires both the map and its inverse to be $C^1$. The isometry equation uses the manifold derivative mfderiv. Smoothness is smoothness in manifold charts of order ∞ for the underlying map.

The following material from the source is outside the formal statement. The background regularity results for differentiable Riemannian isometries and for $C^2$ pseudo-Finsler isometries.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030008/mo-433240) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `e740c137dea0f7cdf0bc47d5b7ce2a433112206e`. The [Lean statement](statement.lean) has SHA-256 `507f75bde7b064aa1ffd86104537673686672c1181da6e4350ee97abc5c08f7c`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-433240)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
