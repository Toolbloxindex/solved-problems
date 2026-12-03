# Homogeneous metrics on compact Lie groups: formal statement

[Source problem](https://mathoverflow.net/questions/420270) (2022)

For compact connected Lie groups G, the selected problem is “Is any homogeneous Riemannian metric on $G$ necessarily isometric to a left-invariant metric on $G$?” Homogeneity means that for each pair of points there is a Riemannian self-isometry sending the first point to the second. The target metric is on the same Lie group.

## What the formal statement says

The statement formalizes the following problem. For compact connected Lie groups G, the selected problem is “Is any homogeneous Riemannian metric on $G$ necessarily isometric to a left-invariant metric on $G$?” Homogeneity means that for each pair of points there is a Riemannian self-isometry sending the first point to the second. The target metric is on the same Lie group.

## Scope notes

The Lie group is a Hausdorff, second-countable real smooth manifold without boundary with model Euclidean space ℝ (the n indices starting at zero), where n : ℕ can be zero. lie group supplies smooth multiplication and inversion and a smooth manifold structure, and compactness and connected space apply to the underlying topology. Metrics use cont m diff riemannian metric at smoothness ∞ on the tangent bundle. Its boundedness condition on the tangent unit balls is automatic in finite dimensions. A Riemannian isometry is a smooth diffeomorphism whose differential pulls back the target inner product to the source inner product. Left invariance requires this for every left multiplication diffeomorphism. The quantification includes semisimple groups and all other compact connected Lie groups.

The following material from the source is outside the formal statement. The homogeneous-space description by stabilizer quotients, the relation between left- and right-invariant metrics via inversion, the classification examples and broader problem in the edit, and the comments about diffeomorphic Lie groups.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030007/mo-420270) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174918)

## Verification

Accepted by the official LeftToSolve checker at pin `5dbb53e472e0283d1df983f6aa2fb978478b9391`. The [Lean statement](statement.lean) has SHA-256 `36b34923a2f845b8334575118abdeb30e8edc28578f3ae5c5ed2f27c5fff5229`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-420270)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
