# Does the derivative of a BV function with no jump part vanish on level sets?: formal statement

[Source problem](https://mathoverflow.net/questions/389436) (2021)

For the precise representative of a real-valued BV function with zero jump part, the problem is ‘is it true that $|Du|(u^{-1}(p)) = 0$ for all $p \in \mathbb R$?’.

## What the formal statement says

For every integer $n>0$, let $u:\mathbb R^n\to\mathbb R$ be Lebesgue integrable with a distributional gradient $Du$ given by a vector measure of finite total variation, and suppose $u$ agrees with its approximate limit wherever that limit exists. If $|Du|$ gives zero mass to the set of points with distinct approximate limits in opposite half-balls, then for every $p\in\mathbb R$ the level set $\{x:u(x)=p\}$ has $|Du|$ outer measure zero.

## Scope notes

The dimension is a positive natural number. The domain is Euclidean space ℝ (the n indices starting at zero) with Lebesgue measure volume. BV means global Lebesgue integrability and a distributional gradient represented by a vector measure of finite total variation. The gradient identity uses smooth compactly supported real test functions and Bochner and vector measure integrals. The approximate limits use the density of deviations in Euclidean balls as the positive radius tends to zero. At approximate jump points the two limits in opposite half-balls are distinct. The jump part is the restriction of the derivative to the approximate jump set, so its vanishing is expressed by zero total variation on that set. The representative agrees with every existing approximate limit and may take arbitrary values elsewhere. variation is evaluated on the singleton preimage as an outer measure.

The following material from the source is outside the formal statement. The identification of the derivative with the classical gradient in the smooth case, the one-dimensional argument, and the slicing characterization mentioned in the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-389436) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175291)

## Verification

Accepted by the official LeftToSolve checker at pin `ecdbbc903022e09897d8cc86d66d3b94aecd89f7`. The [Lean statement](statement.lean) has SHA-256 `791deb11e8fa2a34e0ebb771f55ee41cd9a654ba8be7b3fb7fc37732953416fc`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-389436)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
