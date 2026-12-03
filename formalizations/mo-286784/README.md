# Is there a weak isometric completion to a $W^{2,2}$ isometric immersion?: formal statement

[Source problem](https://mathoverflow.net/questions/286784) (2017)

Given a smooth Riemannian metric on real ambient space and a $W^{2,2}$ isometric immersion of a lower-dimensional closed unit disk, the problem asks for a $W^{1,2}$ section on the metric normal bundle that completes the weak differential to an orientation-preserving isometry almost everywhere. Does there exist $q\in W^{1,2}(D;ND^*\otimes\mathbb{R}^d)$ such that $$ dF \oplus q \in \text{SO}(g,e) \, \,? $$.

## What the formal statement says

Given a smooth Riemannian metric on real ambient space and a $W^{2,2}$ isometric immersion of a lower-dimensional closed unit disk, the problem asks for a $W^{1,2}$ section on the metric normal bundle that completes the weak differential to an orientation-preserving isometry almost everywhere. There exists $q\in W^{1,2}(D;ND^*\otimes\mathbb{R}^d)$ such that $$ dF \oplus q \in \text{SO}(g,e) \, \,. $$.

## Scope notes

Dimensions are natural numbers and the disk occupies the first k coordinate directions. Coordinates, matrices and their entries are real. Smoothness uses continuous differentiability, and the metric is a field of positive definite matrices. Sobolev spaces on the closed disk are defined on its interior, with no boundary condition, using the restricted Lebesgue measure, membership in the stated Lp space and the weak derivative identity against compactly supported smooth tests. Functions on the disk are represented by ambient functions whose exterior values are arbitrary. The induced Riemannian volume has a smooth, strictly positive density on the closed disk, and gives the same Sobolev regularity and almost-everywhere conditions. The weak Jacobian is given entry by entry in the disk coordinates. A section on the metric normal bundle is represented by its ambient linear map extended by zero on the fixed tangent space. This represents section regularity since the metric tangent-normal splitting is smooth. Matrix transpose and multiplication express the Euclidean pullback metrics. Positive determinant uses the standard orientations of both copies of the ambient real vector space.

The following material from the source is outside the formal statement. The codimension-one positive answer and uniqueness, the observation about choices in higher codimension, and the motivation from the energy scaling of thin elastic sheets.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `d8acaf2e31586acb067818af4386da08d2475bdb`. The [Lean statement](statement.lean) has SHA-256 `e44259b5f3d5105d9b98ff8102871466f3186c0bdb9305de8317cdd7554696ac`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-286784)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
