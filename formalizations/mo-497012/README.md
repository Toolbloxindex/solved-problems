# Are the degrees of parabolic Kazhdan–Lusztig polynomials for an affine Weyl group bounded?: formal statement

[Source problem](https://mathoverflow.net/questions/497012) (2025)

The problem asks, “Is the degree of $n_{y,x}$ bounded as $x,y$ runs through all pairs of elements in $W$ corresponding to alcoves in the dominant Weyl chamber?” For each affine Weyl group associated to a simple root system, a single bound must work for all such pairs with Soergel's normalization of Deodhar's polynomials.

## What the formal statement says

For every irreducible affine Weyl type there is a natural-number bound $B$ such that, for each pair $x,y$ of minimal representatives of cosets of the form $W_f x$ for the finite Weyl subgroup $W_f$, there exists an antispherical vector with leading term at $x$ whose coefficient at $y$ has degree at most $B$. The vector is bar invariant in Soergel’s normalization, with leading coefficient 1, coefficients in $vℤ[v]$ at lower Bruhat positions, and zero coefficients elsewhere. The bound depends only on the type, and the zero coefficient has degree $-∞$.

## Scope notes

Simple root systems are finite, reduced, irreducible and crystallographic. The classified affine diagrams present these groups via coxeter matrix. Node 0 is affine, the other nodes generate the finite Weyl group W_f, an edge label 0 represents infinite order, and a missing edge has label 2. The fundamental alcove is in the dominant chamber, and the alcove of an element is its left action on that alcove. Dominant alcoves are indexed by the minimal representatives of the cosets W_f x, detected by Coxeter length. Bruhat order uses the reduced subword condition. The antispherical right module uses H_s^2 = (v⁻¹ - v) H_s + 1 and the finite sign character H_s ↦ -v. Its standard-basis vectors are encoded by finitely supported functions with coefficients in laurent polynomial ℤ. The polynomial n_{y,x} is the coefficient at y in the bar-invariant vector with leading term at x and lower coefficients in v ℤ[v]. Degree is the largest exponent of v in with a least element adjoined ℤ with degree bottom for zero, and the bound is a natural number.

The following material from the source is outside the formal statement. The suggested comparison with the maximum degree of Lusztig's polynomials, including the rank-at-most-two observation, their finiteness and the tentative positive-root bound, and Soergel's relation for sufficiently deep alcoves.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174238)

## Verification

Accepted by the official LeftToSolve checker at pin `b1915d4f69eec3abdc15ee71a7f96b95d1b6fc79`. The [Lean statement](statement.lean) has SHA-256 `6e2f1fac3e031cdabe46c9a05d16501e02dbf40112322fcfd459083fd9d7cf8e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-497012)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
