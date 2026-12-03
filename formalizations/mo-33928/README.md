# A problem about connected inner limiting sets: formal statement

[Source problem](https://mathoverflow.net/questions/33928) (2010)

The ambient space is a finite-dimensional Euclidean space or an infinite-dimensional separable Banach space. An inner limiting set is a countable intersection of ambient open sets.

## What the formal statement says

The statement formalizes the following problem. The ambient space is a finite-dimensional Euclidean space or an infinite-dimensional separable Banach space. An inner limiting set is a countable intersection of ambient open sets. Does every infinite connected inner limiting subset of M contain an infinite connected proper subset H and a point p that is not a limit point of H?

## Scope notes

The ambient space is a normed real vector space with its norm topology. The Euclidean alternative uses a linear isometry equivalence with Euclidean space ℝ (the n indices starting at zero) for a natural number n, including zero. The Banach alternative uses complete space, separable space and the negation of finite dimensional ℝ M. A complex Banach space can be viewed over the reals with the same norm and topology. The subsets are Set M with infinitude, connected and, for the original subset, IsGδ. The subset H is strictly contained in the original subset, which also contains p. A limit point is an accumulation point of H in the ambient space, expressed by acc pt p (principal H) using the punctured neighborhood filter.

The following material from the source is outside the formal statement. The comments' characterization by complete metrizability and separability, their Polish-space reformulation and suggested duplicate, and the partial answer's discussion of local path connectedness and basic neighborhoods.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030008/mo-33928)

## Verification

Accepted by the official LeftToSolve checker at pin `1aa9c4b1892bbdb6a4d9f1131473b77f57620b15`. The [Lean statement](statement.lean) has SHA-256 `02bde68e1cf4a8143ac4423f9acb98549855bb9adc8c82e85879baf1abfef1c8`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-33928)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
