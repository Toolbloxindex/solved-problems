# A derivation with no inducing holomorphic vector field

Consider the complex surface obtained by compactifying both ends of each fiber of $(x,y)\mapsto xy$. Its middle chart is $\mathbb C^2$. Add two charts, one with coordinates $(z,u)$ and one with coordinates $(z,v)$. On $u\ne0$ the first chart meets the middle chart at $(x,y)=(1/u,zu)$, and on $v\ne0$ the second meets it at $(x,y)=(zv,1/v)$. The resulting surface has coordinates in $\mathbb C\times(\mathbb P^1)^2$, with the two added sections represented by $(z,\infty,0)$ and $(z,0,\infty)$. This realization gives the Hausdorff and second-countable topology, and the charts give a connected complex manifold.

Let $\pi$ be the projection to $z$. For $z\ne0$, its fiber is a complex hyperbola with its two ends added, hence a projective line. Every holomorphic function $f$ on the surface is constant on these fibers by compactness. The map $s(z)=(1,z)$ in the middle chart is a holomorphic section of $\pi$. Therefore $f=(f\circ s)\circ\pi$ over $z\ne0$, and the equality extends to the zero fiber by continuity since its complement is dense.

We can consequently differentiate global holomorphic functions in the base variable:
$$
D(f)=(f\circ s)'\circ\pi.
$$
This defines a complex-linear derivation by the product rule and gives $D(\pi)=1$. At the point $(0,0)$ in the middle chart, however, $d\pi=d(xy)=0$. Any vector field would induce a derivation sending $\pi$ to a function vanishing at that point. The constructed derivation does not do so. [Original MathOverflow problem](https://mathoverflow.net/questions/295221)
