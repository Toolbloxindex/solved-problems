# A more general version of the Fejér–Riesz theorem: formal statement

[Source problem](https://mathoverflow.net/questions/396787) (2021)

> If $p(x, z)\geq 0$ for every $(x, z)\in X\times\mathbb{T}$, is it still true that there exists a function $q$ of the same type as $p$ such that $p(x, z)=|q(x, z)|^2$ for every $(x, z)\in X\times\mathbb{T}$?

## What the formal statement says

For every compact topological space $X$, every integer $N\ge0$, and all continuous coefficients $c_k:X\to\mathbb C$, if $p(x,z)=\sum_{k=-N}^{N}c_k(x)z^k$ is real and nonnegative for every $x\in X$ and $|z|=1$, then there exist an integer $M\ge0$ and continuous coefficients $d_k:X\to\mathbb C$ such that $p(x,z)=\left|\sum_{k=-M}^{M}d_k(x)z^k\right|^2$ for all such $x$ and $z$.

## Scope notes

X is a topological space with compactness. The torus is complex unit Circle. A natural number N bounds the integer exponents on both sides, and the coefficients indexed by the inclusive interval from -N to N are continuous maps C(X, ℂ). Evaluation uses integer powers of the nonzero circle coordinate, with x and z as separate arguments. A complex value is nonnegative when its real part is nonnegative and its imaginary part is zero. The squared norm is real and is embedded in ℂ for the equality. The factor has the same Laurent polynomial form with its own finite exponent bound.

The following material from the source is outside the formal statement. the classical scalar theorem as a separate assertion, the proposed dependence on the choice of compact space, the remark about the operator Fejér–Riesz theorem, or the comment about sums of squares and perturbations.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-396787) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174798)

## Verification

Accepted by the official LeftToSolve checker at pin `94d203a65ce51a76f798f46436df8031b918da73`. The [Lean statement](statement.lean) has SHA-256 `d29b73c215ed002292e83343c41dbd219bd99e133a4ce30bb22d3f91104e9e51`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-396787)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
