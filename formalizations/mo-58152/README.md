# Exotic smoothness and parallelizability: formal statement

[Source problem](https://mathoverflow.net/questions/58152) (2011)

Suppose that a manifold has some exotic structures,and is parallelizable with respect to one of them ,is that manifold also parallelizable with respect to other smooth structures?

## What the formal statement says

Let $M$ be a Hausdorff, second-countable real smooth $n$-manifold without boundary, for any $n\ge 0$, and suppose its tangent bundle has a smooth global frame and that some such $n$-manifold is homeomorphic to $M$ but not diffeomorphic to it. Then every Hausdorff, second-countable real smooth $n$-manifold without boundary that is homeomorphic to $M$ also has a smooth global tangent frame.

## Scope notes

A manifold is a Hausdorff, second-countable, finite-dimensional real smooth manifold without boundary. Its dimension is a natural number n, including zero, and its smoothing is given by a system of compatible local charts over Euclidean space ℝ (the n indices starting at zero) and compatible manifold charts (𝓡 n) ∞. Smoothings of the same topological manifold are represented by homeomorphic manifolds of dimension n. The chosen smoothing has an exotic alternative if one of those manifolds is not smoothly diffeomorphic to it. Parallelizability means that the n indices starting at zero indexes a family of smooth sections of the tangent bundle whose values form a real vector-space basis at every point.

The formal statement covers the source problem under these conventions.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175344)

## Verification

Accepted by the official LeftToSolve checker at pin `d3fc8a71f2649d6d0804106a27998f433c38a769`. The [Lean statement](statement.lean) has SHA-256 `a19f39133c33ec413ec782e6e198edbbaddd56fe6bcb02dfafce8fc62244108e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-58152)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
