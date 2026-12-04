# Ultrapower(ultrapower) = ultrapower: formal statement

[Source problem](https://mathoverflow.net/questions/426077) (2022)

Is there a nonprincipal ultrafilter $\omega$ on $\mathbb N$ such that for any metric space $M$ there is an isometry $$(M^\omega)^\omega\to M^\omega?$$ The source's paraphrase asks for the two ultrapowers to be isometric.

## What the formal statement says

There is a single nonprincipal ultrafilter $\omega$ on $\mathbb N$ such that for every metric space $M$ there is a distance-preserving bijection $(M^\omega)^\omega\to M^\omega$. Both stages use $\omega$ and take all sequences modulo zero ultralimit distance, allowing distances in $[0,\infty]$.

## Scope notes

The index type is ℕ. Nonprincipality means that the ultrafilter refines the cofinite filter. Each ultrapower consists of all sequences modulo zero ultralimit distance, with the limit taken in the compact Hausdorff space ENNReal. The two iterations use the same ultrafilter. The original spaces carry metric space structure and range over Type u, with u a universe parameter. The quotient carries its extended distance as an EDist. An isometry here is a bijection preserving that distance. This includes spaces of infinite diameter.

The following material from the source is outside the formal statement. The harmonic-sequence example and the negative result discussed under an additional condition on the isometry.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-426077) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `48787d671245334ae39909bb348c9de7d0bd8058`. The [Lean statement](statement.lean) has SHA-256 `a512a7a7e68bf706c8cace63119c1894388e9b6ab2d5e3df601fbbdb18adead8`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-426077)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
