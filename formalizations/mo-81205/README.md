# Nonstandard algebraic geometry: shadows of varieties: formal statement

[Source problem](https://mathoverflow.net/questions/81205) (2011)

If V is a variety in $P({\mathbb K}^{n+1})$, is the shadow of V a variety in $P({\mathbb C}^{n+1})$ ? The claim is that the shadow of every projective zero locus of finitely many homogeneous polynomials over the nonstandard complex field is a projective zero locus of finitely many homogeneous polynomials over the standard complex field, in the same ambient dimension.

## What the formal statement says

For every proper ordered real closed extension $H$ of $\mathbb R$ and every $n\ge 0$, let $V\subseteq\mathbb P^n(\overline H)$ be the common zero locus of finitely many homogeneous polynomials. Its shadow is the common zero locus of finitely many homogeneous polynomials in $\mathbb P^n(\mathbb C)$. A complex projective point lies in the shadow if it and some point of $V$ admit homogeneous representatives whose corresponding real and imaginary parts differ by less than every positive standard real in absolute value, using a fixed square root of $-1$ in $\overline H$.

## Scope notes

The dimension n is a natural number, and vectors have coordinates indexed by the indices below n + 1. Projectivization identifies nonzero vectors up to nonzero scalar multiplication. A finite list of equations is indexed by the m indices starting at zero; each multivariate polynomial has its own homogeneous degree. Vanishing can be tested on chosen representative because the equations are homogeneous. The standard fields are ℝ and ℂ. The hyperreal field is an arbitrary proper ordered real closed extension of ℝ, equivalently a proper elementary extension as an ordered field. Its algebraic closure realizes its complexification, with real and imaginary coordinates taken relative to a chosen square root of -1. Two coordinates are infinitesimally close when each of the real and imaginary differences has absolute value smaller than every positive standard real. Membership in the shadow uses an existential choice of both projective representatives.

The following material from the source is outside the formal statement. The single-equation standard-part description, the assertion for projective subspaces, and the suggested connection with Bishop's theorem.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-81205) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `fafcc65e3c617d3fb267f3ccb68e9efdf6c6c1d9`. The [Lean statement](statement.lean) has SHA-256 `082c1684abf8129ae8abc429a52739fc8ce03f028cb9428b398252e2507475b0`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-81205)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
