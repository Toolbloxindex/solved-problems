# A counterexample to extension of projective modules across a regular divisor

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/300755) (2018).

**Counterexample.** A finitely generated projective module on the complement of a regular affine divisor need not extend to a finitely generated projective module on the regular affine ambient scheme.

## Proof

Let $A=\mathbb R[x,y,z]$, a regular ring, and let $f=x^2+y^2+z^2-x$. The quotient $A/(f)$ is regular. Its Jacobian derivatives are $2x-1,2y,2z$, whose common zero does not satisfy $f=0$, even over an algebraic closure. Put $B=A[1/f]$. The row $(x,y,z):B^3\to B$ has a right inverse with column $(x-1,y,z)^{\mathsf T}/f$. Its kernel $N$ is therefore finitely generated projective.

Evaluate the real points of $\operatorname{Spec}B$ on the sphere of radius two centered at the origin. There $f=4-x\ge2$, and evaluation preserves the split kernel of the row. At each point of the sphere this kernel is the tangent plane orthogonal to its radius vector. Thus $N$ gives the real tangent bundle.

If a finitely generated projective $A$-module $M$ extended $N$, write $M$ as the image of a polynomial idempotent on a finite free module. Evaluating that matrix on all real points gives a continuous vector bundle on $\mathbb R^3$. Its restriction to the sphere would be the tangent bundle, because an isomorphism of the localized projective modules induces an isomorphism on their bundles of images. Every vector bundle over the contractible paracompact space $\mathbb R^3$ is trivial, hence its restriction to the sphere is trivial. The tangent bundle of the two-sphere is not trivial by the hairy ball theorem. This contradiction proves the claim.

## Lean statements

- `OMA.S_mo_300755.main` states the proposed extension along localization at an element with regular quotient. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-300755/statement.lean).
- `OMA.disproof` uses the tangent bundle of the two-sphere to obstruct extension. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-300755/proof.lean).
