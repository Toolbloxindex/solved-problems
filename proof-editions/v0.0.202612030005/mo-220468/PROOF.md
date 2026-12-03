# An obstruction to functorial choices of equivariant extensions

There are a compact Lie group $K$ and a $K$-space $Y$ satisfying the fixed-space conditions of the source for which continuous equivariant extensions cannot be chosen compatibly with composition of all subgroup inclusions.

Take $K=\{1,-1\}$ acting by sign on $Y=\mathbb R^{\mathbb N}\setminus\{0\}$, with the product topology. There are no $K$-fixed points. The only proper subgroup is trivial, and $Y$ is contractible. To contract it, use the straight-line homotopy from the identity to the right shift $S(x)=(0,x_0,x_1,\ldots)$. This homotopy never meets zero because the right shift has no nonzero eigenvectors. Then interpolate from $S(x)$ to $e_0$, staying nonzero by the first coordinate as soon as the coefficient of $e_0$ is positive.

On the underlying set of the circle, let $p$ be the involution that fixes every fourth root of unity and sends each other point to its inverse. Use two versions of the circle as compact Lie groups. In the first use the ordinary law and topology. In the second transport both by $p$, meaning that the coordinate of the underlying point $z$ in the ordinary circle is $p(z)$. This second group is a compact Lie group via its transported smooth structure, regardless of the continuity of $p$ in the first topology.

The fourth roots form a common finite subgroup with the same law in both versions, since $p$ fixes them. For every $m=2(4n+1)$ the $m$-th roots also form such a common subgroup. Their intersection with the fourth roots is exactly $K$, and on that finite group $p$ agrees everywhere with inversion, which is an automorphism. All these finite subgroups have their discrete topology and contain $K$ literally as the same two elements.

Choose an equivariant map $f:K\to Y$, for instance $f(1)=e_0$ and $f(-1)=-e_0$. Supposing the extension choices exist, extend $f$ to the two circles and express the results as continuous maps $F_0,F_1$ in ordinary circle coordinates. Factoring either extension through a common finite subgroup $H$ gives the same map on $H$, by the composition law and the extension property. Hence $F_0(z)=F_1(p(z))$ for each point $z$ in every common subgroup.

At $z=i$ this gives $F_0(i)=F_1(i)$. Take $z_n=\exp(2\pi i n/(4n+1))$ in the group of order $2(4n+1)$. These points tend to $i$, and $p(z_n)=z_n^{-1}$ by the restriction of $p$ to that group. Continuity and Hausdorffness give $F_0(i)=F_1(-i)$. But $K$ acts in the ordinary coordinates of the second circle by multiplication, so equivariance gives $F_1(-i)=-F_1(i)$. This forces a fixed point in $Y$, which is impossible.

[Source problem](https://mathoverflow.net/questions/220468)
