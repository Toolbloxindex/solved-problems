# Fibrations with non-simply connected base and rational homology: formal statement

[Source problem](https://mathoverflow.net/questions/95848) (2012)

Let $p\colon E\to B$ be a fibration with fibres simply connected and homotopy equivalent to a compact CW-complex. Must $p_*\colon H_3(E;\mathbb{Q})\to H_3(B;\mathbb{Q})$ be surjective?

## What the formal statement says

For every Serre fibration $p:E\to B$ over an arbitrary base, if each fibre is simply connected and homotopy equivalent to a compact Hausdorff CW complex, then the induced map $p_*:H_3(E;\mathbb Q)\to H_3(B;\mathbb Q)$ on unreduced singular homology is surjective.

## Scope notes

The source comment specifies Serre fibrations. The spaces are arbitrary the category of topological spaces objects in a common universe. A Serre fibration lifts homotopies on every cube $[0,1]^n$ for $n\in\mathbb{N}$, including the point cube at $n=0$, with a prescribed lift at time zero. Every fibre is the inverse image of its base point with the subspace topology. Simple connectedness uses simply connected space. Each fibre has a homotopy equivalence in the sense of homotopy equiv to a compact Hausdorff space whose entire underlying set carries a cw complex structure. Homology is unreduced singular homology in degree three with coefficient module $\mathbb{Q}$ over $\mathbb{Q}$, using ULift to place the coefficient module in the required universe. Surjectivity is on the underlying function of the homology map induced by $p$.

The following material from the source is outside the formal statement. The simply connected base case with a finite-dimensional fibre, the punctured torus example for finite-dimensional fibres, the bundle gerbe application, the locally trivial bundle problems, and the answer and comments about vanishing fibre homology and coinvariants.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174633)

## Verification

Accepted by the official LeftToSolve checker at pin `e26322f602db05ee63eb5fc67dc7343af1391b23`. The [Lean statement](statement.lean) has SHA-256 `dfcec2b3a72732c6d387845f2260585a732923a8c9e7d0f2e9cc6ca0ec8c2185`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-95848)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
