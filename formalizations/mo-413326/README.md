# Dimension changes from global to local immersion: formal statement

[Source problem](https://mathoverflow.net/questions/413326) (2022)

Given a finite CW complex of dimension $n$, can it be locally immersed into $\mathbb{R}^{2n}$? By local immersion I mean in the sense of Spivak, i.e., every point has a neighborhood where the function is one-one.

## What the formal statement says

The statement formalizes the following problem. Given a finite CW complex of dimension $n$, can it be locally immersed into $\mathbb{R}^{2n}$? By local immersion I mean in the sense of Spivak, i.e., every point has a neighborhood where the function is one-one. The claim asserts the existence of one such continuous map for each complex.

## Scope notes

The dimension $n$ is a natural number. The Hausdorff space X has a CWComplex structure on its whole carrier. finite means there are finitely many cells in total. Exact dimension $n$ means there is an $n$-cell and there are no higher-dimensional cells. The target is Euclidean space ℝ (the indices below 2 * n), with $2n$ real coordinates indexed from zero. The map is a continuous map, and locally injective means every point belongs to an open set on which that same map is injective.

The following material from the source is outside the formal statement. The introductory assertion about global immersion into Euclidean space and the motivating assertion about global immersion of the indicated Moore spaces into $\mathbb{R}^{2n+1}$.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174605)

## Verification

Accepted by the official LeftToSolve checker at pin `6737bb0be648c4273e8663c852447d6ee6600910`. The [Lean statement](statement.lean) has SHA-256 `8f1699e28d0bdd0f0fb02070cc94277733e2986652cdc9f754dceec01417b00e`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-413326)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
