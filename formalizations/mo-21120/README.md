# A Diophantine decision problem: formal statement

[Source problem](https://mathoverflow.net/questions/21120) (2010)

The certificate for a system is an integer-coefficient polynomial whose value lies strictly between zero and one at every point of the real solution set. The catalogue asks, “Is it effectively decidable whether a given system $\theta$ has no integer solutions "for trivial reasons"?

## What the formal statement says

There is a single total computable Boolean function on natural-number codes that decides the following property for every finite system of strict or weak polynomial inequalities with integer coefficients, in any finite dimension. It returns true exactly when some integer-coefficient polynomial $h$ in the same variables maps the entire real solution set into the open interval $(0,1)$.

## Scope notes

The input gives a natural dimension $n$ and a finite list of simultaneous polynomial inequalities. Points of $\mathbb{R}^n$ are functions from the n indices starting at zero to ℝ, with coordinates indexed from zero. Each inequality compares an integer polynomial with zero using either < or ≤. Subtracting the sides and choosing their order handles either direction of comparison. An input polynomial is a sum of monomials, each given by an integer coefficient and a list of coordinate indices whose values are multiplied. Repeated indices give powers, an empty product is one, and an empty sum is zero. Membership in the solution set requires every inequality to hold, including vacuous satisfaction of an empty list. The certificate uses multivariate polynomial (the n indices starting at zero) ℤ and multivariate polynomial.eval₂ with the integer-to-real ring homomorphism. Effective decidability means one total Computable Boolean function of the standard encode natural-number input, correct on every system in every dimension.

The following material from the source is outside the formal statement. The problem in the comment about certifying failure of the condition without exhibiting an integer solution, the answer's observation about evaluation at integer points, and its suggested connection to Hilbert's tenth problem.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-21120) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175372)

## Verification

Accepted by the official LeftToSolve checker at pin `a330f154574d82420b65a3cd814916243cf5455a`. The [Lean statement](statement.lean) has SHA-256 `274e95862d8727b50adf79ea4bf2efc34fed8a389db8eb011c592e9e995ddf8b`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-21120)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
