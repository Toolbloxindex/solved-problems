# Does a tetrahedral complex in ℝ³ with a “2-spherical” boundary have to be a 3D ball: formal statement

[Source problem](https://mathoverflow.net/questions/95287) (2012)

Let a finite collection of closed tetrahedra in real Euclidean 3-space meet along common faces, with union a topological manifold with boundary. For any subcollection T, suppose the union of the triangular faces belonging to exactly one tetrahedron of T is homeomorphic to the 2-sphere. "Does it follow that $T$ is homeomorphic to a 3d ball?

## What the formal statement says

Let $S$ be a finite collection of closed tetrahedra in $\mathbb R^3$ such that any two distinct tetrahedra with nonempty intersection meet in a common face, and assume $\bigcup S$ admits charts modeled on the closed Euclidean half-space of dimension three. For every subcollection $T\subseteq S$, if the union of the triangular faces incident to exactly one tetrahedron of $T$ is homeomorphic to the 2-sphere, then $\bigcup T$ is homeomorphic to the closed 3-ball.

## Scope notes

Tetrahedra and their faces are sets in Euclidean space ℝ (the 3 indices starting at zero), represented by the closed convex hulls of the vertices of affine simplices and their faces. Face dimensions are natural numbers, and the common-face condition is on distinct tetrahedra with nonempty intersection. Collections are sets of geometric tetrahedra, so incidence counts distinct tetrahedra. Each union has its subspace topology. The manifold hypothesis uses the existence of a a system of compatible local charts structure on the ambient union over the closed Euclidean half-space of dimension 3. The 2-sphere and the closed 3-ball are the unit sphere and unit closed ball about the origin. Homeomorphism is expressed by Nonempty of Homeomorph type.

The following material from the source is outside the formal statement. The follow-up request for a counterexample in the event of a negative answer.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `248b72868d098b306b4842c50aaf10e9e0b3ad6f`. The [Lean statement](statement.lean) has SHA-256 `dcc247aaff318a6b2be85fa4c8aeabe08530c3b4f419f5815184ca375ef29589`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-95287)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
