# Existence of A ⊂ ℝⁿ of finite measure with Fourier transform 1̂ₐ in every Lᵠ for q > 1, but with 1ₐ failing to be an Lᵖ Fourier multiplier for some 1 < p < ∞: formal statement

[Source problem](https://mathoverflow.net/questions/284613) (2017)

Is there some $n \in \Bbb{N}$, and a set $A \subset \Bbb{R}^n$ of finite measure such that the Fourier transform $\widehat{1_A}$ of its indicator function satisfies $\widehat{1_A} \in \bigcap_{q > 1} L^q$, but such that there is some $p \in (1,\infty)$ such that $1_A$ is not a Fourier multiplier for $L^p$, i.e., such that the map $L^p \to L^p, g \mapsto g \ast \widehat{1_A}$ is not bounded (and thus not even well-defined).

## What the formal statement says

For some natural number $n$ there is a Lebesgue-measurable set $A\subseteq\mathbb R^n$ of finite measure whose indicator has Fourier transform $k$ in $L^q$ for every real $q>1$. For some real $p$ with $1<p<\infty$, no finite $C\geq 0$ ensures both $g*k\in L^p$ and $\|g*k\|_p\leq C\|g\|_p$ for every complex-valued $g\in L^p(\mathbb R^n)$.

## Scope notes

The dimension is a natural number, and Euclidean space ℝ (the n indices starting at zero) is ℝⁿ with its usual Lebesgue volume. null measurable set expresses measurability for the completion of that volume, and finite measure means volume A < ⊤. The indicator takes complex values, and 𝓕 is Euclidean Fourier transform with the negative sign and the 2π convention. The exponents q and p are real and finite, represented in membership in the stated Lp space and the extended Lp norm by of real. Bounded convolution means that convolution using complex multiplication and Lebesgue volume maps every Lᵖ input into Lᵖ and satisfies a uniform Lᵖ norm bound with a finite constant. This is expressed for function representatives, with membership and norms taken almost everywhere. For the kernels in the problem, Hölder's inequality with q = p/(p−1) gives pointwise integrability of the convolution for every Lᵖ input.

The following material from the source is outside the formal statement. The general convolution counterexample, the examples and regularity claims about domains, the comments about transference, and the Parseval frame motivation.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-284613) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189871)

## Verification

Accepted by the official LeftToSolve checker at pin `23cba0eac60fcd637c7c7d00c19f5c50ede19a0e`. The [Lean statement](statement.lean) has SHA-256 `eba1ac79594748941b975b27c89dfd0ae3a3d8b1e2ad66a6c081d6b338f3b42e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-284613)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
