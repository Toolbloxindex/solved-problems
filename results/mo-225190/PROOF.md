# One irreducible linear section does not imply generic irreducibility

For a smooth irreducible affine variety over $\mathbb C$, one irreducible positive-dimensional linear section need not imply that the generic positive-dimensional section is irreducible. Here generic means on a dense relatively open subset of the locus of planes with positive-dimensional intersection. The official LeftToSolve checker verified the counterexample in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/225190)

In coordinates $(x,y,z,t)$ on $\mathbb C^4$, take $X$ cut out by $x(y-2)=1$ and $xz=y^2$. Eliminating $y,z$ identifies $X$ with the smooth irreducible surface $\mathbb G_m\times\mathbb A^1$ with coordinates $(x,t)$. In the Grassmannian chart where projection to $(x,t)$ is invertible, write a two-plane as $y=bx+dt$ and $z=cx+et$. In its intersection with $X$ put $s=t/x$, which is defined since $x\ne0$. The equations become

$$
(b+ds)^2=c+es,\qquad (b+ds)x^2-2x-1=0.
$$

If either $d$ or $e$ is nonzero, the first is a nonzero polynomial in $s$ and hence has only finitely many solutions. For each of these the second is a nonzero polynomial in $x$, so this intersection is finite. Thus every positive-dimensional section in this chart has $d=e=0$ and $c=b^2$. Its intersection consists of the lines with $x$ one of the roots of $bx^2-2x-1=0$, and $t$ arbitrary. At $b=-1$ the only root is $-1$, giving one irreducible line. For $b\notin\{0,-1\}$ there are two distinct nonzero roots, giving two disjoint lines and hence a reducible section.

The additional conditions that projection to $(y,t)$ and to $(x+y,t)$ be invertible are open nonvanishing conditions on minors. On the positive-dimensional sections of our chart they say exactly $b\ne0$ and $b\ne-1$. This gives a nonempty relatively open subset of the positive-dimensional locus all of whose sections are reducible. A dense set of irreducible sections would meet it. Therefore the proposed generic conclusion fails.
