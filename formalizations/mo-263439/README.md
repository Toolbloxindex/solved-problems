# Compact subgroups of general linear groups over affinoid algebras: formal statement

[Source problem](https://mathoverflow.net/questions/263439) (2017)

Let $k$ be a finite extension of $\mathbb{Q}_p$ and let $(A,A^0)$ be a $k$-affinoid algebra with $A^0$ its subring of power bounded elements. Suppose given a compact subgroup, L, of $GL_n(A)$, is it true that there exists an element $g \in GL_n(A)$ such that $gLg^{-1} \subset GL_n(A^0)$?

## What the formal statement says

For every prime $p$, finite normed extension $k$ of $\mathbb Q_p$, and commutative $k$-affinoid algebra $A$ with its quotient topology from a Tate algebra in finitely many variables, every compact subgroup $L\subseteq\mathrm{GL}_n(A)$ in the units topology admits a single conjugating matrix $g\in\mathrm{GL}_n(A)$, for any nonnegative integer $n$. For every $\ell\in L$, all entries of $g\ell g^{-1}$ and of its inverse are power bounded, meaning their sets of nonnegative powers are von Neumann bounded over $k$.

## Scope notes

The prime $p$, the matrix size $n$, the independent number of Tate variables, and the exponents in the power sequence are natural numbers. The scalar field $k$ is a finite-dimensional normed field extension of Padic p with its extended $p$-adic norm. The Tate algebra is presented as a complete normed commutative ring with a dense $k$-algebra map from multivariate polynomials preserving the Gauss norm, the maximum coefficient norm with value zero on the zero polynomial. The $k$-algebra $A$ has the quotient topology from a surjective $k$-algebra map out of this completion. Power boundedness is von Neumann boundedness over $k$ of the set of nonnegative powers, including the zeroth power. Matrices are indexed by the n indices starting at zero with the product topology. general linear group has the units topology, and compactness is compact on the subgroup's underlying set. Membership in the image of $GL_n(A^0)$ means that the matrix and its inverse both have power bounded entries. The inclusion allows equality.

The following material from the source is outside the formal statement. The local field case as a separate assertion, the proposed lattice construction, the comments on reduction, normality and singularities, and the variant concerning the punctured closed unit disk.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-263439) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175596)

## Verification

Accepted by the official LeftToSolve checker at pin `c39d7001d3b4dd852b3dd43b0adb884bdb89c8b8`. The [Lean statement](statement.lean) has SHA-256 `df39352c56c6eb703216972e0a978c7463e6dd54beb889ec6c50c330c88664f3`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-263439)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
