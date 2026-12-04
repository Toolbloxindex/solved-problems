# Almost sure transversality of smooth random maps: formal statement

[Source problem](https://mathoverflow.net/questions/178350) (2014)

For positive integers $N\geq n$, let $\bu$ be a Gaussian random map $\bR^N\to\bR^n$ whose sample maps are almost surely smooth and whose evaluation at each point has nondegenerate covariance. “I claim that under the above assumptions one can conclude that $0\in\bR^n$ is almost surely a regular value of $\bu$.

## What the formal statement says

For all integers $N\ge n\ge 1$, let $u$ be a random map from $\mathbb R^N$ to $\mathbb R^n$ on any probability space, with measurable point evaluations, jointly Gaussian laws for finite collections of evaluations, and almost surely smooth sample maps. If every point evaluation has a law absolutely continuous with respect to Lebesgue measure on $\mathbb R^n$, then almost surely the sample map has a surjective Fréchet derivative at every point where it takes the value zero.

## Scope notes

The dimensions are positive natural numbers and the real Euclidean spaces are indexed by Fin N and the n indices starting at zero. The process is represented by measurable point evaluations on an arbitrary probability space. gaussian process requires joint Gaussian laws for finite sets of evaluations and allows arbitrary means. Almost sure statements use the measure's almost-everywhere filter. Smoothness is continuous differentiability ℝ ∞. The covariance hypothesis uses its equivalent absolute-continuity formulation for the evaluation law, with volume the Lebesgue measure on the target. For every zero of a sample map, regularity requires a surjective Fréchet derivative, expressed using Fréchet differentiability at the point.

The following material from the source is outside the formal statement. The proper-vector-subspace characterization of 0-jet ampleness, the equal-dimension reference, the result under 1-jet ampleness, and the finite-dimensional ample-family argument.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/179967)

## Verification

Accepted by the official LeftToSolve checker at pin `cfdd342d0bc61f4fbb18a873ac9904c5b425b587`. The [Lean statement](statement.lean) has SHA-256 `9998d76118ba9afa862f5914bc6879b232d72141da104d5186d0729d8d39a2c1`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-178350)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
