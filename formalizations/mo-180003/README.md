# Disks in Flat Embeddings of Graphs in $\mathbb{R}^3$: formal statement

[Source problem](https://mathoverflow.net/questions/180003) (2014)

For a fixed piecewise linear embedding of a graph in real three-space, suppose each cycle bounds a topologically embedded disk whose interior misses the embedded graph. “Can I assume that these disks are also embedded in $\mathbb{R}^3$ piece-wise linearly?” The claim is that each cycle has such a disk with a piecewise linear embedding.

## What the formal statement says

The statement formalizes the following problem. For a fixed piecewise linear embedding of a graph in real three-space, suppose each cycle bounds a topologically embedded disk whose interior misses the embedded graph. “Can I assume that these disks are also embedded in $\mathbb{R}^3$ piece-wise linearly?” The claim is that each cycle has such a disk with a piecewise linear embedding.

## Scope notes

A finite graph is represented by simple graph on the n indices starting at zero for n : ℕ, with subdivisions available to represent loops and parallel edges. Its geometric realization has coordinate unit vectors as vertices and straight segments as edges. Cycles are closed walks satisfying cycle. Real three-space is the 3 indices starting at zero → ℝ. A disk is parametrized by the closed real triangle with vertices (0, 0), (1, 0), and (0, 1), with its three sides as boundary. Embeddings are expressed as continuous injective maps on their compact domains. Piecewise linear means affine on each member of a finite cover by convex polytopes, using convex hull and affine map.

The following material from the source is outside the formal statement. The linkless embedding theorem and the application of Dehn's lemma suggested in the comments.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `17892db8c4a96abfbd8818513c3cc9a828e3a084`. The [Lean statement](statement.lean) has SHA-256 `f09265f29372d021bb27c4d31e9064d5290ab4f7070fda9a200c5622d809dcc0`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-180003)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
