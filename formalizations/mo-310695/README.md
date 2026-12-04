# Asymptotically invariant maps and strongly ergodic actions: formal statement

[Source problem](https://mathoverflow.net/questions/310695) (2018)

A countable group acts strongly ergodically on a probability measure space, and a sequence of measurable maps into a complete separable metric space has distances to all its group translates tending to zero at almost every point. The problem asks: Could it be true that these maps are asymptotically constant, in the sense that $\lim_{k \to \infty} d_Y(\sigma_k(x),\sigma_k(y))=0$ for almost every $x,y \in X$?

## What the formal statement says

Let a countable group $\Gamma$ act on a probability space $(X,\mu)$ by measure-preserving transformations, with strong ergodicity in the sense that any sequence of measurable sets $A_k$ satisfying $\mu(A_k\mathbin{\triangle}\gamma A_k)\to 0$ for every $\gamma\in\Gamma$ also satisfies $\mu(A_k)(1-\mu(A_k))\to 0$. For any complete separable metric space $Y$ with its Borel structure and any sequence of measurable maps $\sigma_k:X\to Y$, assume that on a single set of full $\mu$-measure, $d_Y(\sigma_k(x),\sigma_k(\gamma x))\to 0$ for every $\gamma\in\Gamma$. Then $d_Y(\sigma_k(x),\sigma_k(y))\to 0$ for $(\mu\times\mu)$-almost every $(x,y)$.

## Scope notes

The action is a left a group or monoid action by measure preserving maps, and probability measure requires total mass one. Strong ergodicity is the source comment's condition on sequences of measurable sets, using the image under each group element, symm diff for set symmetric difference, and real for real-valued probabilities. The target has its Borel measurable space. Both sequences are indexed by ℕ, starting at zero, and every limit is Tendsto from at top to the real neighborhood filter 𝓝 0. The invariance hypothesis uses one μ-full set for all group elements. Almost every pair means almost everywhere for the product measure μ.prod μ on the product measurable space.

The following material from the source is outside the formal statement. The answers' convergence-in-measure results for special targets, the auxiliary results on bounded functions and disjoint covers, and the observation about sequences with a pointwise almost-everywhere limit.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-310695) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `e5ad944dde513530fe8069e0c707dbb81997e6cd`. The [Lean statement](statement.lean) has SHA-256 `4119d59336b3661957ac74bcf7fd878ff63cfd9c8f54e141312fda28ef8faa54`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-310695)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
