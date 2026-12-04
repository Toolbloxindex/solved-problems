# Multivariate Weierstrass preparation theorem?: formal statement

[Source problem](https://mathoverflow.net/questions/348205) (2019)

Let $K$ be a complete local field, $C$ its completed algebraic closure, and $\mathfrak m$ the elements of the integral closure of $\mathcal O_K$ in $C$ with norm strictly less than one. Take a square system of formal power series over $\mathcal O_K$ whose Jacobian determinant at the origin is nonzero and a point in $\mathfrak m^n$.

## What the formal statement says

Let $K$ be a complete, locally compact, nontrivially normed nonarchimedean field and $C$ its completed algebraic closure. For any $n\ge 0$, take $n$ formal power series in $n$ variables over the ring of integers $\mathcal O_K$ whose Jacobian determinant at the origin is nonzero, and take $x\in C^n$ with each coordinate integral over $\mathcal O_K$ and of norm strictly less than one. If the monomial terms of each series evaluated at $x$ sum to zero, then every coordinate of $x$ belongs to the separable closure of $K$ in $C$.

## Scope notes

The local field is a complete, locally compact, nontrivially normed nonarchimedean field with a real-valued norm. The completed algebraic closure is a complete algebraically closed nonarchimedean normed extension with an isometric structure map and dense algebraic elements. The ring of integers is the valuation subring of the nonnegative real-valued norm, and integrality in the extension is monic-polynomial condition. The natural number $n$ indexes both variables and equations by the n indices starting at zero, with formal index zero corresponding to source index one. If $n=0$, the coordinate assertions are empty. The series are mv power series, the Jacobian entries are the constant coefficients of formal partial derivatives, and the zero condition uses has sum over all finitely supported natural exponents for each component. The conclusion uses relative separable closure in $C$.

The following material from the source is outside the formal statement. the request for references, the univariate assertion as a separate result, or the variants discussed in the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-348205) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174766)

## Verification

Accepted by the official LeftToSolve checker at pin `3cb5028de03f003a32db556d390dd5f085c4d21d`. The [Lean statement](statement.lean) has SHA-256 `81152d32d7c781c29b6bf997646a6a36001a9dc9b3b2142ba1165fd3a8fd4e84`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-348205)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
