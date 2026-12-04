# Approximating a subclass of L²(ℝ) by Schwartz functions within a similar subclass: formal statement

[Source problem](https://mathoverflow.net/questions/395566) (2021)

The problem asks, “can I approximate a nonnegative $L^2$ function on $\mathbb{R}_+$ with nonnegative coefficients $\{ f_n \}$ by a nonnegative Schwartz function on $\mathbb{R}_+$ with again nonnegative coefficients?” The approximation is in the $L^2$ norm, and both functions have nonnegative coefficients at every Laguerre index.

## What the formal statement says

Let $f$ be a real $L^2([0,\infty))$ function that is nonnegative almost everywhere for Lebesgue measure and whose integrals against $e^{-x/2}L_n(x)$ are nonnegative for every $n\ge0$, where $L_n$ is the ordinary Laguerre polynomial. For every $\varepsilon>0$, there is a real Schwartz function $g$ on $\mathbb R$ whose restriction to $[0,\infty)$ is pointwise nonnegative and has all the same nonnegativity conditions on its Laguerre coefficients, with $\|f-g\|_{L^2([0,\infty))}<\varepsilon$.

## Scope notes

The half-line is $[0,\infty)$ with Lebesgue measure, represented by restriction of volume on $\mathbb{R}$. The functions are real valued. The target is represented by a function satisfying membership in the stated Lp space at exponent 2 and is nonnegative almost everywhere. The approximants are restrictions of real schwartz map functions, using the Schwartz class smooth up to zero, with pointwise nonnegativity on the half-line. The Laguerre index runs over $\mathbb{N}$ starting at zero. The ordinary Laguerre polynomial is given by its rational monomial coefficients, cast to $\mathbb{R}$, and the basis function has the factor $e^{-x/2}$. The coordinates are Lebesgue integrals against these basis functions. Approximation uses the extended Lp norm at exponent 2 with arbitrary positive real tolerance.

The following material from the source is outside the formal statement. The background density, basis and rapid-decay facts as separate claims, the remarks about zero and strictly positive coefficients, the suggested heat-operator approach, or the variants discussed in the answers and comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-395566) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189719)

## Verification

Accepted by the official LeftToSolve checker at pin `dca1fb4c2b3621084455a6ad86e943131516334c`. The [Lean statement](statement.lean) has SHA-256 `f08992adb5e59a4ecf38645a75c2f6aa57c17b4e4884ff958e0fb7cf482a5e4b`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-395566)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
