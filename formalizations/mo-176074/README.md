# Density of rational functions in open Stein: formal statement

[Source problem](https://mathoverflow.net/questions/176074) (2014)

*if $U \subset \mathbb C^n$ is an open Stein and I denote by $\mathcal R(U)$ the set of rational functions on $\mathbb C^n$ whose restriction to $U$ is holomorphic, is it true that the natural inclusion $\mathcal R(U) \to \mathcal H(U)$ is dense?* Here $\mathcal H(U)$ has the topology of uniform convergence on compact subsets of $U$.

## What the formal statement says

For every natural number $n$ and every open Stein set $U\subseteq\mathbb C^n$, with the Stein condition expressed by compactness of the holomorphic hull in $U$ of each compact subset, every holomorphic $f$ on $U$ admits the following approximation. For every compact $K\subseteq U$ and every $\varepsilon>0$, there is a holomorphic $g$ on $U$ with $|g(x)-f(x)|<\varepsilon$ for all $x\in K$ that agrees with a quotient of complex polynomials $p/q$ wherever $q$ is nonzero on $U$, with $q$ a nonzero polynomial.

## Scope notes

The dimension is a natural number, and the ℂ-valued tuples of length n has the finite product topology. open describes the open set U. For such a set the coordinate functions give holomorphic separation and local coordinates, and second countability is inherited from the ambient space. The Stein condition is thus compactness of the holomorphic hull in U of every compact subset of U. Holomorphy is differentiable on ℂ on U, with ambient functions read only on U. A holomorphic rational restriction is a holomorphic function that agrees with a quotient of two multivariate polynomials over ℂ wherever its nonzero denominator polynomial evaluates to a nonzero value in U. Compactness is compact, and compact-open density is expressed using uniform norm error on each compact subset of U for every positive real tolerance.

The following material from the source is outside the formal statement. The one-dimensional Runge theorem, the auxiliary approximation problem for functions holomorphic near a compact set and its suggested implication for density, the remarks on polynomial Runge domains, and the cohomological characterization of Stein spaces from the comment.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-176074) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/188820)

## Verification

Accepted by the official LeftToSolve checker at pin `1b4eb5fb4244c708093b25904def23e87f1df548`. The [Lean statement](statement.lean) has SHA-256 `e30e58984da2436a198093d4f55150bdeae07088304aa428848fa193b3a8460c`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-176074)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
