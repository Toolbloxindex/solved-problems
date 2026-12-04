# Is the complement of a square embedded in a cylinder connected?: formal statement

[Source problem](https://mathoverflow.net/questions/479839) (2024)

For a smooth embedding of a square into a compact cylinder that sends two opposite edges into the respective boundary components and sends the rest of the square's boundary into the interior of the cylinder, the problem concerns the complement of its image. Is it true that $C\setminus f(Q)$ is connected?

## What the formal statement says

Let $f$ be any embedding of $[0,1]^2$ into $[0,1]\times S^1$ with local smooth extensions into $\mathbb R\times\mathbb C$ whose derivatives are injective at every point of the square, including its corners. If the left and right edges map to the rims at heights zero and one, respectively, and the remaining boundary points map to heights strictly between zero and one, then the complement of the image in the cylinder is nonempty and connected.

## Scope notes

The square is the real unit square with its subspace topology. Its ordered opposite edges are the left and right edges, which can be chosen by a Euclidean symmetry and rescaling of the original square. The cylinder is the product of the closed real unit interval with the unit circle in ℂ, with the subspace topology. The heights 0 and 1 label the two boundary components, and heights strictly between them give the manifold interior. A smooth embedding is a embedding whose map has local cont diff on extensions of order ∞ into ℝ × ℂ, with injective real fderiv at every point, including at the edges and corners. The square's boundary is its ambient frontier. The complement of the range f and its connected predicate are taken in the cylinder.

The following material from the source is outside the formal statement. The request for a reference.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-479839) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174531)

## Verification

Accepted by the official LeftToSolve checker at pin `31c30ca6899c6dd1a66b267570edeed880b662a1`. The [Lean statement](statement.lean) has SHA-256 `72bba9e974417daf20d85d0368b1f8d37d6317f8845b4cc7df8e69ec119d4096`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-479839)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
