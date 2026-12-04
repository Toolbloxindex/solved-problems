# Is there a weak isometric completion to a W²,² isometric immersion?: formal statement

[Source problem](https://mathoverflow.net/questions/286784) (2017)

Given a smooth Riemannian metric on real ambient space and a $W^{2,2}$ isometric immersion of a lower-dimensional closed unit disk, the problem asks for a $W^{1,2}$ section on the metric normal bundle that completes the weak differential to an orientation-preserving isometry almost everywhere. Does there exist $q\in W^{1,2}(D;ND^*\otimes\mathbb{R}^d)$ such that $$ dF \oplus q \in \text{SO}(g,e) \, \,? $$.

## What the formal statement says

Let $0\leq k<d$, let $g$ be any smooth Riemannian metric on $\mathbb R^d$, and let $F$ be any $W^{2,2}$ map from the closed unit $k$-disk in the first $k$ coordinate directions to Euclidean $\mathbb R^d$ whose weak differential pulls back the Euclidean metric to the tangential restriction of $g$ almost everywhere. There exists a bundle map $q$ from the $g$-orthogonal normal bundle to $\mathbb R^d$ whose extension by zero on tangent vectors is entrywise $W^{1,2}$, such that $dF\oplus q$ is an orientation-preserving isometry from $(\mathbb R^d,g_x)$ to Euclidean $\mathbb R^d$ for almost every disk point $x$. Sobolev regularity and almost-everywhere conditions are taken on the disk interior, with no boundary condition.

## Scope notes

Dimensions are natural numbers and the disk occupies the first k coordinate directions. Coordinates, matrices and their entries are real. Smoothness uses continuous differentiability, and the metric is a field of positive definite matrices. Sobolev spaces on the closed disk are defined on its interior, with no boundary condition, using the restricted Lebesgue measure, membership in the stated Lp space and the weak derivative identity against compactly supported smooth tests. Functions on the disk are represented by ambient functions whose exterior values are arbitrary. The induced Riemannian volume has a smooth, strictly positive density on the closed disk, and gives the same Sobolev regularity and almost-everywhere conditions. The weak Jacobian is given entry by entry in the disk coordinates. A section on the metric normal bundle is represented by its ambient linear map extended by zero on the fixed tangent space. This represents section regularity since the metric tangent-normal splitting is smooth. Matrix transpose and multiplication express the Euclidean pullback metrics. Positive determinant uses the standard orientations of both copies of the ambient real vector space.

The following material from the source is outside the formal statement. The codimension-one positive answer and uniqueness, the observation about choices in higher codimension, and the motivation from the energy scaling of thin elastic sheets.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `d8acaf2e31586acb067818af4386da08d2475bdb`. The [Lean statement](statement.lean) has SHA-256 `e44259b5f3d5105d9b98ff8102871466f3186c0bdb9305de8317cdd7554696ac`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-286784)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
