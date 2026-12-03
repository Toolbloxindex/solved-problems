# A holomorphic-function derivation with no inducing holomorphic vector field

## Source and exact scope

The 2018 problem asks whether every complex-linear derivation of the algebra of holomorphic functions on a domain in a complex manifold arises by differentiating along a holomorphic vector field. A domain means a nonempty connected open set, with the inherited charts. The ambient complex manifold is finite-dimensional, Hausdorff and second countable. [Original MathOverflow problem](https://mathoverflow.net/questions/295221)

**Counterexample.** There is a connected complex surface $M$ and a complex-linear derivation $D:\mathcal O(M)\to\mathcal O(M)$ for which no holomorphic vector field $V$ satisfies $(Df)(p)=df_p(V(p))$ for every $f\in\mathcal O(M)$ and $p\in M$. The domain is $M$ itself.

## Proof

In $\mathbb C\times\mathbb P^1\times\mathbb P^1$, take the points $(xy,x,y)$ with $x,y$ finite and the points $(z,\infty,0)$ and $(z,0,\infty)$ for arbitrary $z\in\mathbb C$. The topology is Hausdorff and second countable as a subspace. The following three charts, written from parameters to points, cover it:

$$
(x,y)\longmapsto(xy,x,y),\quad
(z,u)\longmapsto(z,1/u,zu),\quad
(z,v)\longmapsto(z,zv,1/v),
$$

where $1/0$ in $\mathbb P^1$ is $\infty$. The ranges are open: in order, they are the loci with both last coordinates finite, with the second coordinate different from $0$, and with the third coordinate different from $0$. The inverses use $(x,y)$, $(z,1/x)$ and $(z,1/y)$ on those loci and are continuous by the projective-line charts. On overlaps with the first chart the transitions use $(xy,1/x)$ or $(xy,1/y)$ and their displayed inverses. On the last two charts' overlap $zu\ne0$, and the transition is $(z,u)\mapsto(z,1/(zu))$ with the reverse formula of the same form. These are holomorphic, so the charts define a complex surface. Each chart range is connected and both of the last two meet the first. Thus $M$ is connected.

Write $\pi$ for the projection to the first coordinate $z$, holomorphic in all three charts. For fixed $z\ne0$, the map $u\mapsto(z,1/u,zu)$ extends continuously from $\mathbb C$ to $\mathbb P^1$, taking $u=\infty$ to $(z,0,\infty)$. Indeed, on the overlap with the last chart the last chart's coordinate is $1/(zu)$, which tends to zero as $u$ tends to infinity. The map covers the whole fiber. If $f$ is holomorphic on $M$, its restriction in the middle formula is an entire function of $u$ and is bounded by the maximum absolute value on this compact image. Liouville's theorem makes it constant. Continuity gives the same value at the added point of the last chart.

The section $s(z)=(z,\infty,0)$ uses the second chart with $u=0$ and is holomorphic. For $z\ne0$ the preceding argument gives $f=f_0\circ\pi$ with $f_0=f\circ s$. In each added chart the equality extends to $z=0$ by continuity in the first parameter. In the first chart, any point with $x\ne0$ already lies in the second chart, and those points are dense in the first chart. Continuity extends the equality there as well.

Now put $Df=f_0'\circ\pi$. This is a holomorphic function, complex linear in $f$. Composition with $s$ respects products, so differentiation and $f=f_0\circ\pi$ give the Leibniz rule. Since $\pi\circ s$ is the identity, $D\pi$ is the constant $1$. At the point in the first chart with $(x,y)=(0,0)$, the differential of $\pi=xy$ is zero. Its value on any tangent vector at that point is zero, whereas $D\pi$ takes value $1$ there. This rules out an inducing field.

## Lean statements

- `OMA.S_mo_295221.main` states the proposed representation of derivations by holomorphic vector fields on connected open sets. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-295221/statement.lean)
- `OMA.disproof` negates this assertion using the three-chart surface and base differentiation. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-295221/proof.lean)
