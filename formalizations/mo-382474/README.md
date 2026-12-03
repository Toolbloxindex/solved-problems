# Poincaré's Lemma in the space of tempered distributions: formal statement

[Source problem](https://mathoverflow.net/questions/382474) (2021)

Does the same result still hold with $f\in \mathcal{S}'(\mathbb{R}^3,\mathbb{R}^3)$ and $u\in \mathcal{S}'(\mathbb{R}^3)$? In other words, every real vector-valued tempered distribution on all of ℝ³ with zero distributional curl is the distributional gradient of a real scalar tempered distribution on ℝ³.

## What the formal statement says

The statement formalizes the following problem. Does the same result still hold with $f\in \mathcal{S}'(\mathbb{R}^3,\mathbb{R}^3)$ and $u\in \mathcal{S}'(\mathbb{R}^3)$? In other words, every real vector-valued tempered distribution on all of ℝ³ with zero distributional curl is the distributional gradient of a real scalar tempered distribution on ℝ³.

## Scope notes

ℝ³ is Euclidean space ℝ (the 3 indices starting at zero), with indices 0, 1, 2 in Cartesian order. Scalar tempered distributions are continuous ℝ-linear functionals on real schwartz map space with its Schwartz topology. Vector-valued tempered distributions are triples of these functionals, with equality and zero taken componentwise. The distributional partial derivative acts by the negative transpose of the corresponding coordinate derivative, built from fderiv clm and eval clm at a standard unit vector. The gradient collects these three derivatives, and the curl uses the standard Cartesian orientation.

The following material from the source is outside the formal statement. the recalled Poincaré lemma for ordinary distributions on compactly supported smooth test functions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030004/mo-382474) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174543)

## Verification

Accepted by the official LeftToSolve checker at pin `9f01ce4f4115833a329dc60026ccf4a4c78ec143`. The [Lean statement](statement.lean) has SHA-256 `9cba171bcf0c9dd49bffe0386b9183ab10afb475315ee78e6bcb08ad2196e896`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-382474)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
