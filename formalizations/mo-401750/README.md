# Product of subgroups of a unipotent algebraic group: formal statement

[Source problem](https://mathoverflow.net/questions/401750) (2021)

Let $G$ be a unipotent algebraic group over an algebraically closed field $k$ of characteristic zero, and let $H$ and $K$ be algebraic subgroups of $G$. Give the closed set $HK$ its reduced closed subvariety structure $(HK)_a$.

## What the formal statement says

Let $k$ be an algebraically closed field of characteristic zero, let $G\subseteq\mathrm{GL}_n(k)$ be unipotent and Zariski closed in the space of matrices, and let $H,K\subseteq G$ be Zariski-closed subgroups. For every commutative $k$-algebra $R$, the matrices over $R$ annihilating the vanishing ideal of the set $HK$ are exactly the ordered products $hk$ with $h\in H(R)$ and $k\in K(R)$, where the points of each subgroup are likewise defined by its vanishing ideal in the matrix entries.

## Scope notes

A closed embedding in a general linear group presents $G$ as a Zariski closed subgroup of the affine space of matrices indexed by the n indices starting at zero for a natural number n. Unipotence means that each matrix minus the identity is nilpotent. The subgroups $H$ and $K$ are closed subgroups in the same coordinates. The reduced closed subvariety determined by a set of $k$-points uses vanishing ideal in the matrix entries. Its $R$-points are matrices whose entries evaluate every polynomial in this ideal to zero using algebra map k R. Both products of point sets use matrix multiplication in the written order. The commutative $k$-algebra may be the zero ring and need not be reduced or finitely generated.

The following material from the source is outside the formal statement. The Kostant–Rosenlicht closedness result and the known equality over $k$ as separate statements, or the comments about finitely generated algebras, torsors, and cohomology.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-401750) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `ca48da717fe6b579f74b2bb2943cb96ee2f3e53f`. The [Lean statement](statement.lean) has SHA-256 `7e4970e2ed131534f42374e25e0aebf232667f63096bda9fa466507b3331189a`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-401750)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
