# Multiplier operators on anisotropic weighted L² spaces: formal statement

[Source problem](https://mathoverflow.net/questions/229789) (2016)

Can we show that $\mathcal{M}: L^2_{\gamma_-,\gamma_+}(\mathbb{R})\to L^2_{\gamma_-,\gamma_+}(\mathbb{R})$ is a bounded invertible operator for any given $\gamma_\pm\in\mathbb{R}$?” The starting operator is the unweighted L² Fourier multiplier with a complex symbol that is bounded and analytic, with bounded analytic reciprocal, on some horizontal strip of positive half-width.

## What the formal statement says

Let $M$ act on complex $L^2(\mathbb R)$ by multiplication by a symbol $m$ after Fourier transform, with equality almost everywhere. Suppose that on some closed strip $|\operatorname{Im}z|\le k_0$ with $k_0>0$, the symbol is nowhere zero and both $m$ and $1/m$ are bounded and holomorphic on a neighborhood of each point of the strip, with boundedness required on the strip itself. For every real pair $\gamma_-,\gamma_+$, there is a bounded complex-linear automorphism with bounded inverse of the weighted $L^2$ space with density $(1+x^2)^{\gamma_-}$ for $x<0$ and $(1+x^2)^{\gamma_+}$ for $x\ge0$, agreeing almost everywhere with $M$ on the intersection with unweighted $L^2$.

## Scope notes

The domain is the real line with Lebesgue measure, and functions have complex values and are identified almost everywhere. L² Fourier transform uses the phase convention with $2\pi$ in the exponential. Analyticity on the closed strip is complex analyticity at every point of the strip. The reciprocal is taken at nonzero symbol values. The weighted space uses Lp for the measure with density equal to the square of the relevant half-line weight. This gives local L² because the density is bounded below by a positive constant on compact sets. The value of the Heaviside function at zero has no effect on the space. The weighted operator is a continuous complex-linear equivalence agreeing with the original multiplier on the intersection of the two spaces.

The following material from the source is outside the formal statement. The background assertion that the equal-exponent case is classical.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-229789) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `b63a241a5180b4a6c0593435cb45b4f344510b33`. The [Lean statement](statement.lean) has SHA-256 `4469ac1bec79716e9df894bc4c5c88eacdb92f85e7d7b6cf099372b8780f0e6e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-229789)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
