# A non-elliptic PDE: formal statement

[Source problem](https://mathoverflow.net/questions/40670) (2010)

I wish to know if this PDE can be solved (for a real smooth function $\rho$) on a compact complex surface X : $\bar{\partial}\partial \rho \wedge \bar{\partial}\partial \rho + \bar{\partial}\partial \rho \wedge \bar{\partial}\partial \sigma + \bar{\partial}\partial \sigma \wedge \bar{\partial}\partial \sigma = 0$ where $\sigma$ is a given smooth real function on X.

## What the formal statement says

On every nonempty compact Hausdorff complex surface $X$, each smooth real-valued function $\sigma$ admits a smooth real-valued function $\rho$ such that $A\wedge A+A\wedge B+B\wedge B=0$ at every point, where $A=\bar\partial\partial\rho$ and $B=\bar\partial\partial\sigma$. The equation is imposed on the top-degree coefficient in local complex coordinates using unscaled Wirtinger derivatives.

## Scope notes

X is nonempty and uses compactness and T2Space, with a system of compatible local charts model the ℂ-valued tuples of length 2 and compatible manifold charts at complex analytic order ω. Charts take values in open sets with no boundary. Disconnected surfaces are allowed. Real smoothness is smoothness in manifold charts of order ∞ using the same charts over ℝ. In the preferred chart at each point, two applications of fderiv over ℝ give the Hessian. The mixed Dolbeault derivative is represented by a 2-by-2 complex Matrix using unscaled Wirtinger derivatives and the basis ordered with the barred differential first. The wedge equation sets the sum of its three coefficients in the corresponding top-degree basis equal to zero.

The following material from the source is outside the formal statement. The real-analytic case mentioned on ℂ², the observation about the linearisation, and the motivation involving Chern character forms.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030023/mo-40670) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189871)

## Verification

Accepted by the official LeftToSolve checker at pin `3be3bd66a6d532b66304868d18abbb23755bef4f`. The [Lean statement](statement.lean) has SHA-256 `6d47a73b204a894f4ea4ea68b33f2d9eb99dbc9c855799404ac257fce7cc29f2`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-40670)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
