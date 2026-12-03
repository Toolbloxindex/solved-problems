# A bound that fails for normalized holomorphic embeddings

There is an injective entire map $F:\mathbb C^2\to\mathbb C^2$ with $F(0)=0$ and $DF(0)=I$ for which no normalized entire automorphism $\phi$ has
$$
\sup_{\|z\|_2=4}\|F(\phi(z))\|_2<5.
$$
Here normalization for $\phi$ means the same value and derivative at zero.

## An embedding with an omitted region

Use the polynomial automorphism
$$
H(x,y)=(u,y/2+u^2),\qquad u=x/2+y^2.
$$
Its inverse is obtained by solving for $y=2(v-u^2)$ and then $x=2(u-y^2)$. In the maximum norm, for $\|z\|_\infty\le1/8$ we have
$$
\|H(z)\|_\infty\le (5/8)\|z\|_\infty,
\qquad
\|H(z)-z/2\|_\infty\le\|z\|_\infty^2.
$$
The first coordinate bound follows from $|x|/2+|y|^2\le(5/8)\|z\|_\infty$, and the second uses $|u|\le\|z\|_\infty$. The same bounds on the quadratic terms give the remainder estimate.

Thus $P_k(z)=2^kH^k(z)$ converges uniformly on the small ball. Indeed the norm of the difference from $P_k$ to $P_{k+1}$ is bounded by $2(25/32)^k\|z\|_\infty^2$. The limit $P$ is holomorphic near zero, fixes zero, has derivative $I$ there by convergence of the derivatives of holomorphic functions, and satisfies $P(H(z))=P(z)/2$. Its local inverse $K$ obeys $K(z/2)=H(K(z))$ after shrinking its domain to a sufficiently small ball. The definitions
$$
F(z)=H^{-k}(K(2^{-k}z))
$$
agree on their overlaps as $k$ increases, so they give an injective entire map with the required normalization. Injectivity follows by using a single sufficiently large $k$ for any two inputs.

This image avoids the region $|y|\ge3$, $|x|\le2|y|$. The region is forward invariant under $H$. There $|u|\ge|y|^2-|y|\ge|y|$, and $|y/2+u^2|\ge|u|^2-|y|/2\ge|u|$. Every point of the image of $F$, however, has a forward iterate in the small ball because $H^kF(z)=K(2^{-k}z)$ for large $k$.

## The obstruction on a complex line

Suppose a normalized $\phi$ achieved the bound. Restrict the second coordinate of $F\circ\phi$ to $(0,w)$, calling the resulting entire function $g(w)$. Then $g'(0)=1$. Cauchy's estimate on $|w|=4$ forces $|g(w)|>3$ somewhere on the circle. At that point the first coordinate of $(F\circ\phi)(0,w)$ has absolute value less than $5$, so the image point is in the omitted region. This is a contradiction.

[Source problem](https://mathoverflow.net/questions/331719)
