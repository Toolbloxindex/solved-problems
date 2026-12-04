# Adjoint orbit of two vectors: formal statement

[Source problem](https://mathoverflow.net/questions/157178) (2014)

For two distinct unit vectors and a hyperplane with normal vector in the Lie algebra of a simple compact real Lie group, the source asks: Given this data, can one always find an element $g\in G$ such that $Ad_g u$ and $Ad_g v$ fall on different sides of $H$? The statement asserts that one group element makes the product of the two adjoint images' inner products with the normal strictly negative.

## What the formal statement says

Let $G$ be a compact Hausdorff finite-dimensional real Lie group that is connected and nonabelian and whose proper closed normal subgroups are discrete. For every symmetric positive-definite bilinear form $B$ on its Lie algebra, every pair of distinct $B$-unit vectors $u,v$, and every nonzero $w$, there is a single $g\in G$ such that $B(\operatorname{Ad}_g u,w)B(\operatorname{Ad}_g v,w)<0$, placing the two images on opposite sides of the hyperplane $B(w,\cdot)=0$.

## Scope notes

The base field is ℝ. The group is a compact Hausdorff smooth Lie group with a finite-dimensional real model and no boundary, using lie group. Simplicity means that the group is connected and nonabelian and its proper closed normal subgroups are discrete. The Lie algebra as a vector space is tangent space at the identity, and mfderiv of conjugation by the given group element gives the adjoint operator. The inner product is an arbitrary symmetric positive-definite real bilinear form. A vector is unit when its pairing with itself is 1. The hyperplane is a real Submodule equal to the kernel of pairing with the specified nonzero normal vector. The claimed separation is the strict sign inequality from the source.

The following material from the source is outside the formal statement. The Schur orthogonality argument for the negative-inner-product case and the related comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030009/mo-157178) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175002)

## Verification

Accepted by the official LeftToSolve checker at pin `92626a44bb13f2d31a458351ba26707ca514be9b`. The [Lean statement](statement.lean) has SHA-256 `9c7c1ed17ed4b0c9b2813963f93fae36d1b235d421888d74700ea870d599b078`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-157178)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
