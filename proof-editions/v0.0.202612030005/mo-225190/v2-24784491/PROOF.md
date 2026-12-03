# A counterexample to generic irreducibility from one irreducible linear section

## Source and exact scope

The 2015 problem asks whether one irreducible positive-dimensional linear section of a smooth affine complex variety forces irreducibility on a dense relatively open subset of the positive-dimensional section locus. The planes are linear subspaces through the origin. A section is its underlying set of complex points, with the affine Zariski topology. Its dimension is the Krull dimension of the quotient by its vanishing ideal. The Grassmannian has the quotient of the Zariski topology on full-rank row frames. [Original MathOverflow problem](https://mathoverflow.net/questions/225190)

**Counterexample.** There is a prime ideal $I\subset\mathbb C[x,y,z,t]$ with smooth quotient for which the locus $Z$ of two-planes meeting $X=V(I)$ in dimension at least one contains a plane with irreducible section. No dense relatively open subset of $Z$ consists entirely of planes with irreducible section.

## Proof

Define $I$ as the kernel of the homomorphism to $\mathbb C[x,x^{-1},t]$ sending the coordinates to $x,2+x^{-1},x^{-1}(2+x^{-1})^2,t$, respectively. The images of $x,y-2,t$ generate the target, so the quotient is the displayed localization of a polynomial ring. It is a domain and is smooth over $\mathbb C$. The equations $x(y-2)=1$ and $xz=y^2$ vanish under the homomorphism. Conversely, at a point satisfying both, $x\ne0$, and evaluation factors through the displayed localization by sending $x,t$ to their point coordinates. Thus these two equations describe $X$.

On the chart where projection to $(x,t)$ is invertible, write the plane as $y=bx+dt$ and $z=cx+et$. Each section point has $x\ne0$. On putting $s=t/x$, the equations become

$$
d^2s^2+(2bd-e)s+b^2-c=0,\qquad
(b+ds)x^2-2x-1=0.
$$

If $d\ne0$ the first polynomial has nonzero quadratic coefficient. If $d=0$ and $e\ne0$ it has nonzero linear coefficient. In either case it has finitely many roots. For each root $s$, the second polynomial has nonzero linear coefficient and hence finitely many roots in $x$. The remaining coordinates are determined by $s$ and $x$, so the section is finite. A finite set has dimension less than one here. Indeed, any prime above its vanishing ideal must contain the evaluation ideal at some point of the set. Otherwise a product of one polynomial from each evaluation ideal, chosen outside the prime, would vanish on the set. Evaluation ideals are maximal, ruling out a strict chain of primes in the quotient. This also covers the empty set, whose vanishing ideal is the whole ring.

Consequently any positive-dimensional section in this chart has $d=e=0$. Such a section is nonempty, and its equation $x^2(c-b^2)=0$ gives $c=b^2$. The section now consists of the lines $(a,ba,b^2a,t)$ with $a$ a root of $ba^2-2a-1=0$ and $t$ arbitrary. Each such line is irreducible: a polynomial in the coordinates restricts to a polynomial in $t$, and a proper closed subset of the line is finite. Every section containing such a line has dimension at least one. Restriction to the line gives a homomorphism of its coordinate ring to $\mathbb C[t]$, and composing with evaluation at $t=0$ gives a second homomorphism. Their kernels are prime and strictly nested because the coordinate $t$ separates them.

For $b=-1$ there is exactly one root $a=-1$, since the equation becomes $-(a+1)^2=0$. If $b\ne0,-1$, the discriminant $4(1+b)$ is nonzero and the polynomial has two distinct roots over $\mathbb C$. Both roots are nonzero by the constant term. The two lines are proper closed subsets of the section, as given by the two coordinate conditions on $x$, so their union is reducible.

Require the three projections to $(x,t)$, $(y,t)$ and $(x+y,t)$ to be invertible. Each requirement is open, since on full-rank frames it is the nonvanishing of a two-by-two determinant. Within $Z$, the first condition gives the chart just analyzed, and the other two require $b\ne0$ and $b\ne-1$. This relatively open family is nonempty, since $b=3$ gives a root at $a=1$ and hence contains a line. Lean checked the numerical substitution and the two nonvanishing conditions for $b=3$. The family contains only reducible sections, so density prevents any subset of irreducible sections from being dense in $Z$.

## Lean statements

- `OMA.S_mo_225190.main` states the proposed implication for arbitrary $k,n$ and smooth affine varieties given by prime ideals. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-225190/statement.lean)
- `OMA.disproof` negates the implication by constructing the surface and two-plane locus above. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-225190/proof.lean)
