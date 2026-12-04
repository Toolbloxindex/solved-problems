# L∞(μ) spaces non-isomorphic to a dual space: formal statement

[Source problem](https://mathoverflow.net/questions/211428) (2015)

Suppose that $L_\infty(\mu)$ is non-isomorphic to a dual space. Is it posible for $L_\infty(\mu)$ to be injective?" The claim is that there exists such a measure with injective $L_\infty(\mu)$.

## What the formal statement says

There is a measure $\mu$ on a measurable space such that the real Banach space $L_\infty(\mu)$ is injective and admits no continuous linear isomorphism to the continuous dual of any real Banach space. Here injectivity means that for every real Banach space $X$ and every linear subspace $Y\subseteq X$, each norm-one continuous linear map from $Y$ to $L_\infty(\mu)$ extends to a norm-one continuous linear map on $X$.

## Scope notes

The scalar field is ℝ. The measure is an arbitrary measure on a measurable space, with no finiteness assumption. $L_\infty(\mu)$ is Lp at exponent ⊤, with functions identified almost everywhere and the essential supremum norm. An isomorphism is a continuous linear equivalence over ℝ. A dual is the space of continuous linear functionals on a complete real normed space. Injectivity means that every norm-one continuous linear map from a linear subspace of a real Banach space has a norm-one extension to the whole space. The measurable space, preduals, and ambient Banach spaces are taken in the same arbitrary universe.

The following material from the source is outside the formal statement. The introductory implication from being isomorphic to a dual to injectivity, its averaging argument, the examples of noninjective spaces, and the discussion of $L_1(\mu)$ as a predual, including the finite set with finite and infinite point masses.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-211428) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175700)

## Verification

Accepted by the official LeftToSolve checker at pin `fd561e6f1b91e9810b7483f6a20ffefe7135bfc4`. The [Lean statement](statement.lean) has SHA-256 `0e31ac887d11e928a1ae20c836715980ada6cb37bb4981c01f90650469d57f20`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-211428)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
