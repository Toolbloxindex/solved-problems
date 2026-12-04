# Viewing an algebraic subset through hyperplane sections: formal statement

[Source problem](https://mathoverflow.net/questions/413598) (2022)

For $n \ge 3$, let $X$ be a path-connected subset of $\Bbb{CP}^n$ in its manifold topology. “If for every complex hyperplane $H \subset \Bbb{CP}^n$, $H \cap X$ is a degree $k$ algebraic hypersurface in $H$ (could be singular or reducible), is it true that $X$ itself is a degree $k$ algebraic hypersurface in $\Bbb{CP}^n$?

## What the formal statement says

For $n\ge 3$, let $X$ be a nonempty path-connected subset of $\mathbb{CP}^n$ and fix a nonnegative integer $k$. If each complex hyperplane section $X\cap H$ is the projective zero locus in $H$ of some nonzero homogeneous polynomial of degree $k$, then $X$ is the projective zero locus in $\mathbb{CP}^n$ of a nonzero homogeneous polynomial of degree $k$, with repeated factors allowed throughout.

## Scope notes

The dimension $n$ and degree $k$ are natural numbers. Complex projective space is Projectivization of the complex coordinate space indexed by the indices below n + 1, with the quotient topology from nonzero vectors in the product topology. Path-connectedness is path connected, which requires nonemptiness. A hyperplane is the projectivization of the kernel of a nonzero complex linear functional. Its section is the preimage of $X$ under the projectivized inclusion. A degree $k$ hypersurface is the zero set on projective points of a nonzero homogeneous multivariate polynomial of degree $k$ in linear coordinates. There are $n$ coordinates on the kernel and $n + 1$ on the ambient vector space, in both cases indexed from zero. Repeated factors are allowed, as in the author's polynomial zero-locus convention. Degree zero gives the empty zero set.

The following material from the source is outside the formal statement. The $n=2$ appendix and the discussion of the quadric-surface motivation.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-413598) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174995)

## Verification

Accepted by the official LeftToSolve checker at pin `3232ab30ecb22c139cfa0421e7a9b2a5b647c517`. The [Lean statement](statement.lean) has SHA-256 `225a8584e6cf3d864250ae95ea0f97c90835d97071716befcfee007de6d1a705`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-413598)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
