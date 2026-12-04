# Sequence of polynomials from linear recursion: decidable or not if all are real-rooted?: formal statement

[Source problem](https://mathoverflow.net/questions/486445) (2025)

Given such a recursion and initial conditions, is it a decidable problem to figure out if all polynomials in the sequence have only real roots? The inputs consist of rational initial polynomials and a finite linear recurrence whose coefficients are polynomials in the variable and the index over the rationals.

## What the formal statement says

There is an algorithm that, given any $k ≥ 1$, initial polynomials $P_1,\ldots,P_k ∈ ℚ[x]$, and lag coefficients $a_1,\ldots,a_k ∈ ℚ[n,x]$, decides whether every complex root of every term in the sequence $P_n=\sum_{j=1}^k a_j(n,x)P_{n-j}$ for $n ≥ k+1$ lies on the real axis. The test includes the initial terms, counts nonzero constants as having only real roots, and treats any zero term as a failure.

## Scope notes

A nonempty finite list gives the length k and pairs the jth initial polynomial with the coefficient of lag j. A univariate polynomial is encoded by a list of rational coefficients in ascending degree. A recurrence coefficient uses such lists for the coefficients of successive powers of the index, starting at index power zero. natural index i denotes the source's term P_{i+1}, and the recurrence applies at source indices n ≥ k + 1. Terms are polynomials over ℚ. A term has only real roots when every complex root after coefficient extension to ℂ has zero imaginary part. Nonzero constants satisfy this condition and the zero polynomial fails it. Decidability means computable pred on the type of finite recurrence inputs.

The following material from the source is outside the formal statement. Decidability of the all-nonzero problem and computation of limit sets of zeros for recurrences with constant coefficients, both mentioned in the comments.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174921)

## Verification

Accepted by the official LeftToSolve checker at pin `2847f93af8be343820614d91ac735b79b6d65442`. The [Lean statement](statement.lean) has SHA-256 `543341de1c21a526373d8d6beffe20eec31e8d404c5f16f673f5cd3ce820889e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-486445)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
