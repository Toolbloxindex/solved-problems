# Are almost-everywhere derivatives of continuous VBG* functions Denjoy–Perron integrable?: formal statement

[Source problem](https://mathoverflow.net/questions/396282) (2021)

If $f:[a, b] \rightarrow \mathbb{R}$ coincides a.e. with the derivative of a continuous $VBG_*$ function $F:[a, b] \rightarrow \mathbb{R}$, is it then the case that $f$ is Denjoy–Perron integrable?

## What the formal statement says

For real $a\le b$, a real-valued function $f$ on $[a,b]$ is Denjoy–Perron integrable if it agrees Lebesgue-almost everywhere with the finite derivative of a continuous function $F$ on that interval and the interval admits a countable cover by sets of bounded restricted variation for $F$. On each covering set, this means a uniform finite bound on the sum of oscillations of $F$ over finite families of closed subintervals with endpoints in that set and pairwise disjoint interiors. Integrability is interpreted as Henstock gauge integrability for $a<b$ and holds automatically on a singleton.

## Scope notes

The endpoints are real and satisfy $a ≤ b$. The functions are represented by real-valued extensions to the real line. All conditions depend only on their restrictions to the closed interval. Continuity is continuous on and a.e. means for Lebesgue measure restricted to the interval. has deriv within at asserts a finite derivative with value $f(x)$. For $VBG_*$, the interval is a union of pieces indexed by the natural numbers. On each piece there is a uniform finite bound for the sum of oscillations on any finite family of closed intervals with pairwise disjoint interiors and both endpoints in that piece. Oscillation is the extended metric diameter of the image of the whole closed subinterval. Denjoy–Perron integrability is Henstock gauge integrability with volume on a one-dimensional box indexed by the 1 indices starting at zero. Every real-valued function is integrable on a singleton interval, with integral zero.

The following material from the source is outside the formal statement. The discussion of variational measures and $ACG_*$, recovery of $F$ by integration, the cases based on the measure of the image of the infinite-derivative set, the proposed singular decomposition, and the edit reporting a counterexample.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-396282) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `430e492d1fe388c2d9d4b291786bfd428e786a35`. The [Lean statement](statement.lean) has SHA-256 `01933472c51f696936112143b85be7918ccb7f8a6b565e87f41c771877bce6d4`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-396282)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
