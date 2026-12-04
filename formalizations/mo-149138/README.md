# Paracompactness and inner product on vector bundles: formal statement

[Source problem](https://mathoverflow.net/questions/149138) (2013)

The problem asks for the converse of the paracompact base theorem: "assume that $X$ is a Hausdorff space such that every vector bundle on $X$ has a continuous inner product, does this imply that $X$ is paracompact?

## What the formal statement says

A Hausdorff space $X$ is paracompact if, for every finite rank $n$, every locally trivial real vector bundle of constant rank $n$ over $X$ admits a continuous family of positive-definite inner products on its fibers.

## Scope notes

The base is a topological space with T2Space, and paracompactness is paracompact space. Vector bundles are locally trivial finite-dimensional real vector bundles. For each rank n : ℕ, including zero, fiber bundle and vector bundle use the standard model Euclidean space ℝ (the n indices starting at zero). The bundle quantifier ranges over arbitrary fiber families with their real vector space structures and fiber and total space topologies, with independent Lean universes for base and fibers. A continuous inner product is the existence of a continuous riemannian metric, a continuous section of fiberwise symmetric positive-definite bilinear forms. Locally varying finite ranks are accounted for by the open-and-closed rank strata.

The following material from the source is outside the formal statement. the forward implication and the continuous selection problems in the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-149138) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189369)

## Verification

Accepted by the official LeftToSolve checker at pin `e11e130015d5e7a76681b45252d44bc7ff93c704`. The [Lean statement](statement.lean) has SHA-256 `556dbd3c5821edf8ef83664533614bf08bd1313b706adeaa7cc85a2a2cf11b8e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-149138)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
