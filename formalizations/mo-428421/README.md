# Functions of polynomial growth on linear algebraic groups: formal statement

[Source problem](https://mathoverflow.net/questions/428421) (2022)

Every holomorphic function of polynomial growth on a complex linear algebraic group is a quotient of a polynomial in the matrix entries by a nonnegative power of the determinant. The problem asks whether "among holomorphic functions on $G$ only polynomials have polynomial growth, i.e. the functions $f:G\to{\mathbb C}$ of the form $$ f(x)=\frac{q(x)}{(\det x)^k},\qquad x\in G, $$ where $q:L_n({\mathbb C})\to{\mathbb C}$ is a polynomial, and $k\in{\mathbb N}=\{0,1,2,...\}$.

## What the formal statement says

Every holomorphic function of polynomial growth on a complex linear algebraic group is a quotient of a polynomial in the matrix entries by a nonnegative power of the determinant. The statement asserts that "among holomorphic functions on $G$ only polynomials have polynomial growth, i.e. The functions $f:G\to{\mathbb C}$ of the form $$ f(x)=\frac{q(x)}{(\det x)^k},\qquad x\in G, $$ where $q:L_n({\mathbb C})\to{\mathbb C}$ is a polynomial, and $k\in{\mathbb N}=\{0,1,2,...\}$.

## Scope notes

The matrix size $n$ and both exponents are natural numbers, and the bound constant is a nonnegative real number. The ambient matrices are indexed by the n indices starting at zero, and $G$ is a subgroup of general linear group over ℂ. A set of multivariate polynomials in the entries defines $G$ by its common zeros among invertible matrices. Holomorphicity means local analytic extendability in the ambient complex matrix coordinates, using analytic on nhd and the usual finite product topology. The growth estimate uses the entrywise sum norm given in the problem and takes the maximum of the norms of the matrix and its inverse. The numerator is a multivariate polynomial, and det is nonzero on the general linear group.

The following material from the source is outside the formal statement. The questioner's report of a proof for the full general linear group using the Riemann extension theorem.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030008/mo-428421)

## Verification

Accepted by the official LeftToSolve checker at pin `0e92283d9a6d87f2b4bd373251c062fa05d8c4d2`. The [Lean statement](statement.lean) has SHA-256 `e91ca266a79a90273f1f842375c859e4fd139aba6b0da226842ce2c183cd0be1`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-428421)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
