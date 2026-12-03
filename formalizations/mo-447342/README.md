# Maximum principle for poly-harmonic equations: formal statement

[Source problem](https://mathoverflow.net/questions/447342) (2023)

The problem is whether every nonnegative, nonzero classical solution of the displayed equation is strictly positive at every point: “if $u_1\geq 0$ and $u_1\neq 0$, and satisfies poly-harmonic equations$$(-\Delta)^m u_1=|u_1|^{\frac{4m}{n-2m}} u_1\quad \text { on }\, \mathbb{R}^n,\quad n>2m, \quad m \geq 1, \mathbb{N}_+,$$ can we obtain $u_1>0$ like the case $m=1$？.

## What the formal statement says

The problem is whether every nonnegative, nonzero classical solution of the displayed equation is strictly positive at every point: “if $u_1\geq 0$ and $u_1\neq 0$, and satisfies poly-harmonic equations$$(-\Delta)^m u_1=|u_1|^{\frac{4m}{n-2m}} u_1\quad \text { on }\, \mathbb{R}^n,\quad n>2m, \quad m \geq 1, \mathbb{N}_+,$$ can we obtain $u_1>0$ like the case $m=1$？.

## Scope notes

The dimension n and order parameter m are natural numbers with 2 * m < n and 1 ≤ m. The real-valued function u is defined on Euclidean space ℝ (the n indices starting at zero). The equation is read classically on the whole space, with continuous differentiability ℝ of order 2 * m and pointwise equality. The notation Δ is Euclidean Laplacian, and ^[m] iterates the operator that negates its output after each application. The exponent is evaluated over ℝ and applied with rpow to the pointwise absolute value. Nonnegativity and strict positivity are pointwise, and u ≠ 0 means that u differs from the zero function.

The following material from the source is outside the formal statement. The introductory assertion that the usual maximum principle gives the result for the second-order equation on its own. The case m = 1 is included in the problem's range.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030007/mo-447342) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/187164)

## Verification

Accepted by the official LeftToSolve checker at pin `28d164caaec52a5b0f9ad4928ca474f73a6cbf50`. The [Lean statement](statement.lean) has SHA-256 `a1153c3f6f2348e33796a0ebcf748c2bc806c61b4278c76258ee16ffd05f4587`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-447342)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
