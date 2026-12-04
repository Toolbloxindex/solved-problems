# Cliques of mutually farthest points on the surface of a convex solid: formal statement

[Source problem](https://mathoverflow.net/questions/511494) (2026)

For each natural number at least four, the claim asks for a three-dimensional convex body with a set of that many boundary points, where each of the other points in the set is farthest from each given point in the intrinsic distance on the boundary. The problem is “Given a $k$>=4, can we always find a $C$ which has maximal geodesic $k$-clique?

## What the formal statement says

For every integer $k\ge 4$, there is a compact convex body with nonempty interior in $\mathbb R^3$ whose boundary contains a set of exactly $k$ points such that, for each point in the set, every other point in the set attains its maximum distance over the entire boundary. Distance is the infimum of Euclidean lengths of continuous boundary paths, and the set of $k$ points may be extendable because additional points can tie for farthest.

## Scope notes

The ambient space is Euclidean space ℝ (the 3 indices starting at zero). A convex body is a compact real-convex set with nonempty interior, and its surface is the subtype given by frontier. Intrinsic distance is the infimum of Euclidean lengths of continuous Paths in that subtype, with length given by e variation on on the whole unit interval and values in ENNReal. A Finset of cardinality k : ℕ represents the clique. For each distinct pair in the clique, the distance from the first point to any boundary point is at most the distance to the second point. This allows ties with additional farthest points.

The following material from the source is outside the formal statement. The sphere and tentative bipyramid examples, the suggested diameter condition, the guesses about four points and higher dimensions, the nonconvex variant, the cited result for a single source point, and the proposed constructions and upper-bound argument in the comments.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-511494) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174813)

## Verification

Accepted by the official LeftToSolve checker at pin `8d9089cb74863a8d1b31d548255b22e35d00ac63`. The [Lean statement](statement.lean) has SHA-256 `62f86fe6d6bd1c7f015e4c4d3bc19acadc45e20b71c193dd5a1b063503645415`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-511494)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
