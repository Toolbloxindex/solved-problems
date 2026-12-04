# Products of spaces containing no copies of ℓ₂(Γ): formal statement

[Source problem](https://mathoverflow.net/questions/163210) (2014)

Given an infinite set $\Gamma$, I would like to know if the class of Banach spaces containing no copies of $\ell_2(\Gamma)$ is stable under finite products." The statement asserts this closure for every infinite index set, including the countable case described in the problem.

## What the formal statement says

For every infinite set $\Gamma$ and either scalar field $\mathbb R$ or $\mathbb C$, if none of the spaces in a finite family of Banach spaces over that field contains a linear subspace isomorphic to $\ell_2(\Gamma)$ by a bounded linear bijection with bounded inverse, then their product with the supremum norm contains no such subspace. This includes the empty product.

## Scope notes

The index set is a type Γ with Infinite Γ. The real and complex scalar conventions are expressed uniformly by RCLike 𝕜, with the same field for all spaces and maps. A Banach space is a complete normed 𝕜-vector space. The space $\ell_2(\Gamma)$ is lp of the constant scalar family on Γ at exponent 2 : ENNReal. A copy is a submodule with its inherited norm that is continuously linearly equivalent to this lp space over 𝕜. A finite product is the dependent function space of a family indexed by the n indices starting at zero for a natural number n, with supremum norm, including the empty product when n = 0.

The following material from the source is outside the formal statement. The total-incomparability characterization used as background for the countable case, and the problem comment's $\ell_p(\Gamma)$ variants, including the $p = 1$ case and the assertions about complemented embeddings.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030026/mo-163210) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189330)

## Verification

Accepted by the official LeftToSolve checker at pin `7ff07a8da1cdd621a2b34011f06ca5135b013b6a`. The [Lean statement](statement.lean) has SHA-256 `813bc5754a0fb3ce6724a1ef54b8a5779063cf9d3507eb0847237a215cb6cd0a`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-163210)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
