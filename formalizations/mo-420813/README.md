# Quantitative Skorokhod embedding: formal statement

[Source problem](https://mathoverflow.net/questions/420813) (2022)

For every centered real random variable of finite second moment, the problem asks for a Skorokhod embedding whose stopping-time variance is bounded using a universal constant: “More precisely, suppose that there is a coupling of $X$ and $N\sim N(0,1)$ such that almost surely $|X-N|\le \epsilon $. Can you find in this case a stopping time $\tau $ such that $X=B_{\tau }$ and also $Var(\tau )\le C \epsilon ^4$?

## What the formal statement says

There is a universal constant $C>0$ such that for every centered square-integrable real random variable $X$ and every $\varepsilon\ge 0$, the following holds if the law of $X$ can be coupled with the standard normal law so that the coupled values differ by at most $\varepsilon$ almost surely. On a probability space chosen for the embedding, there is a real Brownian motion $B$ relative to a filtration and a finite square-integrable stopping time $\tau$ for that filtration such that $B_\tau$ has the law of $X$ and $\operatorname{Var}(\tau)\le C\varepsilon^4$.

## Scope notes

The constant is a positive real and ε is a nonnegative real, including zero. The coupling is a probability measure on the Borel space ℝ × ℝ with marginals given by has law, the second being gaussian real 0 1. The hypotheses on X use the Bochner integral and membership in the stated Lp space at exponent two. Time is indexed by ℝ≥0. The witnesses live on a probability space that can be chosen for the embedding. The equality X = B_τ means that the stopped value has the law of X on that space. The process satisfies brownian real and is Brownian relative to the same filtration used in stopping time. The finite stopping time is coerced to with a greatest element adjoined ℝ≥0 for the stopping-time predicate and to ℝ for variance. Its membership in the stated Lp space condition ensures the variance is finite.

The following material from the source is outside the formal statement. The qualitative Skorokhod embedding theorem and the existence and minimal-variance properties of Root's embedding.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-420813) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175462)

## Verification

Accepted by the official LeftToSolve checker at pin `d3fc8a71f2649d6d0804106a27998f433c38a769`. The [Lean statement](statement.lean) has SHA-256 `fa6a17da0594ab09807cc62f6ea3267c6a7c871a53a7bbab28f48329bbd9d8ff`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-420813)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
