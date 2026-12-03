# localization of the $L^p$ variation for heat equation: formal statement

[Source problem](https://mathoverflow.net/questions/145067) (2013)

Is it true (and how to show) that the variation of the $L^p$ norm at time $t=0$ is concentrated on the initial support $E=supp(u_0)$? Equation (1) makes this precise.

## What the formal statement says

The statement formalizes the following problem. Is it true (and how to show) that the variation of the $L^p$ norm at time $t=0$ is concentrated on the initial support $E=supp(u_0)$? Equation (1) makes this precise. For each closed initial support of positive finite Lebesgue measure and each nonnegative datum in $L^1\cap L^p$ with that support, the $L^p$ norm of the heat-kernel evolution on the complement, divided by time, tends to zero as time decreases to zero.

## Scope notes

The dimension is a positive natural number and the whole space is Euclidean space ℝ (the d indices starting at zero) with Lebesgue measure volume. The finite exponent p is real with 1 < p and enters membership in the stated Lp space and the extended Lp norm via of real. Nonnegativity is almost everywhere. The support of an integrable datum is its closed essential support, the measure support of volume restricted to its nonzero set. The Gaussian kernel uses the Euclidean norm and real powers, and the heat evolution is convolution using real multiplication and Lebesgue measure. Time is strictly positive in both the convolution and the quotient. The limit uses the real right-hand neighborhood filter pulled back to the positive-time subtype. The norm on the complement uses restricted volume. The limit is in ℝ≥0∞, whose topology at zero agrees with the usual topology of nonnegative real values.

The following material from the source is outside the formal statement. Heat-equation solvability, whole-space norm bounds and mass conservation, instantaneous positivity, the estimate away from the support, the fixed-neighborhood limit, interchange of limits, and the later comments on differentiability and weaker growth rates.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030006/mo-145067) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182040)

## Verification

Accepted by the official LeftToSolve checker at pin `37b3997453d77a43c048631451bd54ae18586295`. The [Lean statement](statement.lean) has SHA-256 `311fa6ec868284cc420e46cf4dfa15e72a012471c23a8808ceb8b2329030976c`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-145067)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
