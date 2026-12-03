# A plane foliation whose leaves cannot all acquire nonzero curvature

Put $h=\pi/2$ and let $S$ be the strip given by $|y|<h(1+x^2)$. The map
$$
(x,t)\longmapsto (x,(1+x^2)\arctan t)
$$
is a diffeomorphism from the plane onto $S$. Transport the foliation of $S$ by horizontal plaques to the plane. If a global plane diffeomorphism gave every leaf nonzero curvature, composing with the inverse of the displayed map would give a diffeomorphism $P:S\to\mathbb R^2$ with $\det(P_x,P_{xx})\ne0$ throughout $S$.

On $S$ define
$$
R(x,y)=\frac{\det(P_x,P_{xx})}{\det(P_x,P_y)}.
$$
This is continuous, since the denominator is nonzero. We show that its sign differs weakly at two points in the central substrip $|y|<h$.

For $\sigma=1$ or $-1$, consider rectangles parametrized by $(x,s)\mapsto(x,\sigma s)$ for $-1\le x\le1$ and $0\le s\le r<h$. As $r$ tends to $h$, $P(0,\sigma r)$ leaves every compact subset of the plane, because its inverse tends to a point outside $S$. The two vertical edges, with $s$ allowed up to $h$, and the bottom edge lie in a fixed compact subset of $S$. Take $r$ sufficiently close to $h$ and choose a real linear functional $\ell$ of norm one that maximizes in the direction of $P(0,\sigma r)$. Its value there exceeds its values on those three edges. Therefore a maximum of $\ell\circ P$ on the rectangle occurs at a point $(x,\sigma r)$ with $-1<x<1$.

At that maximum, $\ell(P_x)=0$, $\ell(P_{xx})\le0$, and $\sigma\ell(P_y)\ge0$ by the one-sided derivative at the edge. Since $P_x,P_y$ form a basis, $\ell(P_y)\ne0$. Expressing $P_{xx}$ in that basis shows that its coefficient along $P_y$ is $R$, hence $\ell(P_{xx})=R\ell(P_y)$. It follows that $\sigma R\le0$. The top and bottom choices of $\sigma$ give points of opposite weak signs in the central substrip. Since this substrip is connected, $R$ vanishes somewhere in it, contrary to the proposed curvature condition. [Original MathOverflow problem](https://mathoverflow.net/questions/282440)
