# On mollifiers acting between $L^2$ and Sobolev spaces: formal statement

[Source problem](https://mathoverflow.net/questions/478101) (2024)

For $s>n/2$, let $S_k$ be the subspace of $H^s(\mathbb{R}^n)$ whose functions vanish on $[-k,k]^n \cap 2^{-k}\cdot\mathbb{Z}^n$. The source asks, “is it possible to find a sequence of mollifiers $$J_k: L^2(\mathbb{R}^n) \rightarrow H^s(\mathbb{R}^n)$$ such that the orthogonal projections onto the preimages $J_k^{-1}(S_k)$ converge strongly to 0 in $L^2(\mathbb{R}^n)$ ?

## What the formal statement says

The statement formalizes the following problem. For $s>n/2$, let $S_k$ be the subspace of $H^s(\mathbb{R}^n)$ whose functions vanish on $[-k,k]^n \cap 2^{-k}\cdot\mathbb{Z}^n$. The source asks, “is it possible to find a sequence of mollifiers $$J_k: L^2(\mathbb{R}^n) \rightarrow H^s(\mathbb{R}^n)$$ such that the orthogonal projections onto the preimages $J_k^{-1}(S_k)$ converge strongly to 0 in $L^2(\mathbb{R}^n)$ ?

## Scope notes

The dimension $n$ is natural, the exponent $s$ is real, and formal index $k : \mathbb{N}$ represents source index $k+1$. The lattice uses integer coordinate numerators and a positive dyadic denominator. The domain is real Euclidean space and the functions and kernels are real-valued. $L^2$ is Lp for Lebesgue measure. Sobolev elements are continuous representatives whose complexifications satisfy Bessel-potential predicate mem sobolev with integrability exponent $2$. Mollification uses convolution. The kernels are smooth compactly supported test functions on the whole space and their weak limit is the Dirac delta at the origin in the sense of distributions, tested against all such functions. The preimages are closed submodules of $L^2$ with orthogonal projections given by star projection. Strong convergence means $L^2$ norm convergence on every input.

The following material from the source is outside the formal statement. The closedness, nesting and zero intersection of the $S_k$, the strong convergence of the projections onto $S_k$ in $H^s$, and the analogous statement in $H^s$ using selfadjoint mollifiers.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030005/mo-478101) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/179834)

## Verification

Accepted by the official LeftToSolve checker at pin `a3cea8972f84085790ed73999643eb4d5a060e7a`. The [Lean statement](statement.lean) has SHA-256 `2cc8a25506c21ddf8d51316e28d4263ba4f2c458478fcd82cff1ebd6a4e53e98`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-478101)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
