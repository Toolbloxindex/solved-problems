# Is a vertex- and edge-transitive polytope already a uniform polytope?: formal statement

[Source problem](https://mathoverflow.net/questions/322045) (2019)

Every convex polytope in finite-dimensional Euclidean space whose isometries act transitively on its vertices and on its edges is uniform. “Is every such polytope already a uniform polytope?

## What the formal statement says

The statement formalizes the following problem. Every convex polytope in finite-dimensional Euclidean space whose isometries act transitively on its vertices and on its edges is uniform. “Is every such polytope already a uniform polytope?

## Scope notes

The ambient space is Euclidean space ℝ (the d indices starting at zero) for a natural number d. A polytope is convex hull ℝ of a nonempty Finset of points and may have smaller affine dimension than the ambient space. Faces are Convex ℝ extreme subsets (extreme ℝ), including the whole polytope. Vertices are extreme points ℝ, and edges are faces of real affine dimension one, measured by the finite module dimension of the direction of their affine span ℝ. Each symmetry is a surjective Euclidean isometry (isometry equiv) preserving the set under consideration. Uniformity means vertex transitivity on every nonempty face under that face's own symmetries, with equal edge lengths in every two-dimensional face. Edge length is the diam of the edge segment. A vertex-transitive convex polygon with equal edge lengths is regular, giving the base case for the recursive uniform-face condition.

The following material from the source is outside the formal statement. The suggested strengthening to 1-flag transitivity, the Wythoffian subquestion, and claims about the examples and their faces.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030004/mo-322045) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175514)

## Verification

Accepted by the official LeftToSolve checker at pin `6db6b98e51328604a323e304fd5cdde2d14b65b6`. The [Lean statement](statement.lean) has SHA-256 `8e67bdd72099c35d196ab76b86af63ae21dfd6abcc562586fc105981e5bfe21e`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-322045)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
