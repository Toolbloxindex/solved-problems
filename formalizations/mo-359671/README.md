# Membership problem in general linear group: formal statement

[Source problem](https://mathoverflow.net/questions/359671) (2020)

Given some finitely generated free subgroup $H$ of $\operatorname{GL}_n(\mathbb{Z}[t,t^{-1}])$, and some arbitrary $\omega \in \operatorname{GL}_n(\mathbb{Z}[t,t^{-1}])$, is it decidable whether $\omega \in H$? The proposition asserts that each such subgroup admits an algorithm that decides membership for every ambient group element.

## What the formal statement says

For each nonnegative integer $n$ and each finitely generated free subgroup $H$ of $\operatorname{GL}_n(\mathbb Z[t,t^{-1}])$, there exists a total computable Boolean test on finite lists of terms specified by row, column, integer exponent and integer coefficient. For every list representing a matrix in the ambient group, with coefficients summed at each matching row, column and exponent, the test returns true exactly when the matrix belongs to $H$.

## Scope notes

The dimension is a natural number, including zero, with rows and columns indexed by the n indices starting at zero. The coefficient ring is laurent polynomial ℤ, with integer coefficients and signed integer exponents. The ambient group is general linear group, and the assumptions on the subgroup are fg and free group. Input lists give coordinates, exponents, and coefficients of monomials. Coefficients at the same entry and exponent are added, and an empty sum gives zero. Decidability means existence of a total Computable Boolean test for each fixed subgroup, using Primcodable instances for the list and its components. The test must be correct for every list whose coefficients agree with coeff at each entry of the underlying matrix of an ambient group element.

The following material from the source is outside the formal statement. The conditional request for an explicit algorithm and the comments on subgroups without the freeness assumption and on recursive distortion.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175219)

## Verification

Accepted by the official LeftToSolve checker at pin `fcb99a44f59bd4499549decda8ce1967d3fceed3`. The [Lean statement](statement.lean) has SHA-256 `cfcd1cec980a5910c0500e20e88727eee736b92765df1d4b9c54c097628156d2`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-359671)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
