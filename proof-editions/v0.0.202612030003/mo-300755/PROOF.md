# A projective module that cannot extend across a regular divisor

A finitely generated projective module on the complement of a regular affine divisor need not extend to a finitely generated projective module on the regular affine ambient scheme.

## Proof

Let $A=\mathbb R[x,y,z]$ and let $f=x^2+y^2+z^2-x$. The quotient $A/(f)$ is regular. Its Jacobian derivatives are $2x-1,2y,2z$, whose common zero does not satisfy $f=0$, even over an algebraic closure. Put $B=A[1/f]$. The row $(x,y,z):B^3\to B$ has a right inverse with column $(x-1,y,z)^{\mathsf T}/f$. Its kernel $N$ is therefore finitely generated projective.

Evaluate the real points of $\operatorname{Spec}B$ on the sphere of radius two centered at the origin. There $f=4-x\ge2$, and the kernel of $(x,y,z)$ at each point is the tangent plane of the sphere. Thus $N$ gives its real tangent bundle after this evaluation.

If a finitely generated projective $A$-module $M$ extended $N$, write $M$ as the image of a polynomial idempotent on a finite free module. Evaluating that matrix on all real points gives a continuous vector bundle on $\mathbb R^3$. Its restriction to the sphere would be the tangent bundle, because an isomorphism of the localized projective modules induces an isomorphism on their bundles of images. Every vector bundle over the contractible space $\mathbb R^3$ is trivial, hence its restriction to the sphere is trivial. The tangent bundle of the two-sphere is not trivial by the hairy ball theorem. This contradiction proves the claim.

[Source problem on MathOverflow](https://mathoverflow.net/questions/300755)
