# Computing the measure of the projection on the torus of a semialgebraic set: formal statement

[Source problem](https://mathoverflow.net/questions/101044) (2012)

For a set V in ℝⁿ given by finitely many integer polynomial equations and inequalities, let W consist of the points of the closed unit box congruent coordinatewise modulo 1 to points of V. I would like to know whether or not there is an algorithm for determining if a given rational number is equal to, greater than or less than the Lebesgue measure of $W$.

## What the formal statement says

For any nonnegative integer $n$, let $V\subseteq\mathbb R^n$ be specified by a finite conjunction of integer-polynomial equations, disequations, and weak or strict inequalities, and let $W=[0,1]^n\cap(V+\mathbb Z^n)$. A single total algorithm takes the dimension, the encoded constraints, and a rational $q$ and determines whether $q$ equals, exceeds, or falls below the Lebesgue measure of $W$.

## Scope notes

The input gives a natural dimension n (including zero), a finite conjunction of polynomial constraints, and a rational. An integer polynomial is encoded by a list of monomials with integer coefficients and zero-based natural exponent lists. The decoder uses the first n coordinates, treats absent exponents as zero, and sums the terms in multivariate polynomial ring. The bit pairs (false, false), (false, true), (true, false), and (true, true) compare the polynomial value with zero by equality, disequality, weak less-than, and strict less-than, respectively. Comparisons of two polynomials use their difference in the appropriate order. Congruence means the difference in each coordinate is an integer. volume on the ℝ-valued tuples of length n is product Lebesgue measure, and its real value is used because W is contained in the closed unit box. A single total Computable function must return none for equal, some true for greater, and some false for less.

The following material from the source is outside the formal statement. Deciding whether W is the whole box, obtaining arbitrarily accurate bounds on its measure, computing the measure of V itself, or the bounded-input variant discussed in the answers.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-101044) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175454)

## Verification

Accepted by the official LeftToSolve checker at pin `a330f154574d82420b65a3cd814916243cf5455a`. The [Lean statement](statement.lean) has SHA-256 `0599220642719da574cf932d75ad396b0587714e10dc1168d372afd04d8060a5`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-101044)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
