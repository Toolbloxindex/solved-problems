# A finite-dimensional Lie transformation group containing the affine line group is affine

A Hausdorff second-countable finite-dimensional Lie group acting smoothly and faithfully on the real line cannot contain all affine transformations and also a nonaffine transformation.

## Proof

Let $V$ be the finite-dimensional real space of infinitesimal vector fields of the action, identified with their smooth coefficient functions on the line. It is invariant under pushforward by every group element. Since all translations and dilations occur in the action, $V$ is invariant under the substitutions $x\mapsto x+b$ and $x\mapsto ax$ for $a\ne0$, after absorbing their constant derivative factors.

This space cannot be zero. Otherwise the orbit map of any point would have zero differential and would be constant on each connected component of the group. A second-countable manifold has at most countably many components, but the translations alone give an uncountable orbit. Choose a nonzero coefficient function and translate it so its value at zero is nonzero. Its dilations with scale tending to zero converge pointwise to a nonzero constant. The space $V$ is closed under pointwise limits: evaluations at finitely many points can be chosen to determine all coefficients in any basis of $V$. Thus the constant function $1$ belongs to $V$.

Taking difference quotients of translates shows differentiation preserves $V$. This differentiation operator is conjugate to each nonzero real scalar multiple of itself by dilation. Its finite spectrum over the complex numbers must therefore consist only of zero, so it is nilpotent. Hence every coefficient function in $V$ is a polynomial.

If $g$ acts by a smooth diffeomorphism $h$, the pushforward of the unit constant field has coefficient $h'\circ h^{-1}$ and is therefore a polynomial $P$. It has no real zero because $h$ is a diffeomorphism. If $P$ were nonconstant its degree would be at least two, and $1/P$ would have a convergent integral on each infinite tail. But $(h^{-1})'=1/P$, so $h^{-1}$ would have a finite limit at an infinite end, contradicting that it is a diffeomorphism of the whole real line. Thus $P$ is a nonzero constant, so $h$ is affine. This applies to every group element.

[Source problem on MathOverflow](https://mathoverflow.net/questions/423565)
