# Definition of odd topological K-theory using circles: formal statement

[Source problem](https://mathoverflow.net/questions/378699) (2020)

For each compact Hausdorff space, characterize the image of reduced degree-zero complex K-theory of the one-point compactification of the product with the real line under pullback to the product with the unit circle. “Problem: Can we say that an element of $\tilde{K}^0((X\times\mathbb{R})^+)$ is a difference of vector bundles $E$ and $F$ over $X\times S^1$ such that $E$ and $F$ are trivial over $X\times\{1\}$ and the virtual vector bundle $E-F$ has virtual dimension $0$ over $X\times\{1\}$?

## What the formal statement says

The statement formalizes the following problem. For each compact Hausdorff space, characterize the image of reduced degree-zero complex K-theory of the one-point compactification of the product with the real line under pullback to the product with the unit circle. “Problem: Can we say that an element of $\tilde{K}^0((X\times\mathbb{R})^+)$ is a difference of vector bundles $E$ and $F$ over $X\times S^1$ such that $E$ and $F$ are trivial over $X\times\{1\}$ and the virtual vector bundle $E-F$ has virtual dimension $0$ over $X\times\{1\}$?

## Scope notes

The base space has arbitrary type universe and may be empty. real and complex fields, complex unit Circle, product topology and one point are used. The map from the product with the circle sends the slice at 1 to infinity and uses stereographic projection with real coordinate im(z)/(1 - re(z)) off the slice. Finite-dimensional complex bundles on the compact Hausdorff bases are represented by images of continuous idempotent matrix fields, with natural numbers indexing matrix sizes. Bundle isomorphisms are continuous matrices inducing inverse linear maps on the images. Virtual classes are represented by differences modulo stable isomorphism of the cross sums. Reduced classes are the differences with equal fiber dimensions at infinity. Triviality on the slice means isomorphism to a constant identity matrix field of some fixed finite rank. Virtual dimension zero means equality of the natural-number fiber dimensions at every point of the slice.

The following material from the source is outside the formal statement. The comments' relative K-theory description with a chosen isomorphism between the two restrictions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030002/mo-378699) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/173930)

## Verification

Accepted by the official LeftToSolve checker at pin `da9812d82419e832f9c46a318d738ffd2f53bf7b`. The [Lean statement](statement.lean) has SHA-256 `7a49addfebbddbf4fb9da430f00924179720df1828d183f34a2c92708609c901`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-378699)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
