# Which polytopes have compact realization spaces?: formal statement

[Source problem](https://mathoverflow.net/questions/482644) (2024)

Are there convex polytopes for which the realization space modulo projective transformations is compact but not discrete?” The claim is that there exists such a convex polytope.

## What the formal statement says

There exists a nonempty convex polytope $P$ in some finite-dimensional real space whose projective realization space is compact and nondiscrete. Its realizations are enumerations of distinct vertices whose convex hulls have the same face order as $P$, including the empty and whole faces, and they carry the subspace topology from the vertex coordinates. The quotient identifies two realizations whenever an invertible linear map in homogeneous coordinates carries one entire hull onto the other within the affine chart, regardless of vertex ordering.

## Scope notes

The ambient dimension and the vertex count are natural numbers. The ambient space is the ℝ-valued tuples of length d and a nonempty polytope is represented by an enumeration of its distinct vertices, indexed by the indices below n + 1. The polytope is their convex hull and its vertices are its extreme points. Combinatorial equivalence is isomorphism of the inclusion orders on all faces, including the empty and whole faces. The realization space has the subspace topology from the product topology on vertex coordinates. Its projective quotient has the quotient topology. Enumerations carry no labels in the quotient. Projectivities are represented by invertible real linear maps on homogeneous coordinates [1 : x] and must carry the whole polytope onto the other within the affine chart. Compactness and discreteness use compactness and discrete topology.

The following material from the source is outside the formal statement. The finite-realization examples, the universality and stable equivalence discussion, and the observation about dimensions at most three.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-482644) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175234)

## Verification

Accepted by the official LeftToSolve checker at pin `c803926a397ba7bf00a17c8ff8577fc9e2c53874`. The [Lean statement](statement.lean) has SHA-256 `e7ce7bce680ec32a7feac806f602a1b03841a779fd26e633fd31b0b15e0ff455`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-482644)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
