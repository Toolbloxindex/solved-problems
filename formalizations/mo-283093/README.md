# Does this iterated Delaunay triangulation process always "explode"?: formal statement

[Source problem](https://mathoverflow.net/questions/283093) (2017)

The problem asks whether some initial noncollinear triangle generates point sets that never contain three distinct collinear sites and whose diameters stay bounded. “Is there any initial triangle that does not lead to a $3$-points-collinear or nearly collinear triangle?

## What the formal statement says

There exist three noncollinear sites in the Euclidean plane and a real bound $B$ such that at every stage, including the initial stage, the site set has diameter at most $B$ and contains no three distinct collinear points. Each round retains the current sites and adds the circumcenter of every nondegenerate triangle of current sites whose open circumdisk contains no current site.

## Scope notes

Sites lie in the real Euclidean plane Euclidean space ℝ (the 2 indices starting at zero). The initial sites are the range of an affinely independent triple. Stages are indexed by ℕ, with stage zero the initial set. Each stage keeps every site and adds all centers of empty open circumdisks through a nondegenerate triangle of sites, using simplex, circumcenter, circumradius, and ball. These centers are the circumcenters of the triangular faces of a Delaunay triangulation. A cocircular Delaunay cell contributes the same center for any triangulation of that cell. Exact collinearity is Collinear on the range of an injective triple of sites. Near collinearity means that for every real bound, some stage has strictly greater diam. Each stage is finite because it adds at most one center per nondegenerate triple.

The following material from the source is outside the formal statement. The numerical examples, the small-area observations, and the angle observations and angular-map suggestion in the comments and answer.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-283093) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174804)

## Verification

Accepted by the official LeftToSolve checker at pin `938111cf712f92d0396aaeb853f8318828eaf97d`. The [Lean statement](statement.lean) has SHA-256 `730a367b6a7a63fd801b35fd4b04dada305503f00312780e5f293a496f271472`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-283093)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
