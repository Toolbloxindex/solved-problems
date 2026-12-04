# Étale-local infinitesimal lifting property: formal statement

[Source problem](https://mathoverflow.net/questions/377149) (2020)

For every morphism of quasi-compact quasi-separated schemes, global lifting against all affine square-zero thickenings is equivalent to lifting against those thickenings after an affine étale cover of the base of each lifting diagram. The problem asks, "Do we get an equivalent notion?

## What the formal statement says

Fix a morphism $f:X\to Y$ between quasi-compact, quasi-separated schemes, and consider every compatible pair of maps from $\operatorname{Spec}(R/I)$ to $X$ and from $\operatorname{Spec}(R)$ to $Y$, where $I$ is a square-zero ideal of a commutative ring $R$. The requirement that every pair admit a lift over $\operatorname{Spec}(R)$ is equivalent to the requirement that every pair admit a lift after pulling the diagram back along some surjective étale morphism from an affine scheme. The suggested fppf variant is outside this equivalence.

## Scope notes

Schemes and commutative rings live in the same arbitrary universe. Quasi-compactness and quasi-separatedness are properties of the underlying spaces, expressed by compactness and quasi separated space. For an ideal I of R, the thickening is Spec applied contravariantly to the quotient map R → R/I, with I^2 = 0 expressed as equality to the bottom ideal. An R-point is a scheme morphism from Spec R. An affine étale cover is a surjective étale morphism from the spectrum of a commutative ring, using Surjective and Etale. The original point over the quotient is restricted to that cover by the scheme pullback of the quotient immersion.

The following material from the source is outside the formal statement. The suggested variant for the fppf topology.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-377149) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/187164)

## Verification

Accepted by the official LeftToSolve checker at pin `036821d72608340a1ee96d78b3724f14141c0876`. The [Lean statement](statement.lean) has SHA-256 `91a308aac10a5546748c9cb9b3a87a3788cf9bbfb1b0fa2846fe3c7c30df7044`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-377149)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
