# A counterexample to finiteness of limit cycles on connected affine surfaces

## Source and exact scope

Ali Taghavi asked whether a polynomial vector field on a connected two-dimensional affine manifold must have only finitely many limit cycles. The surface in the checked statement is real, Hausdorff, second countable, and without boundary. Polynomiality is local in the given affine charts. A periodic orbit is the image of a nonconstant integral curve defined for all real times with a positive period. It is a limit cycle if an open neighborhood of that image contains no other entire periodic orbit. [MathOverflow 500613 (2025)](https://mathoverflow.net/questions/500613).

**Counterexample.** There is a connected real affine surface with the conventions above and a locally polynomial vector field for which the set of limit-cycle images is infinite.

## Proof

Use the complex plane with coordinate $w$ as the underlying surface and let $z=e^w$. For each $w_0$, take the chart $w\mapsto e^w$ on the strip $|\operatorname{Im}(w-w_0)|<\pi$. This is a homeomorphism onto an open subset of the plane: translating by $-w_0$ puts the strip in the domain of the principal exponential chart, and multiplication by $e^{w_0}$ carries its image to the desired open set. All transition maps are identities on their overlap domains, since the charts are restrictions of the same map. The plane is connected, Hausdorff, and second countable.

In these charts take the field
$$
F(z)=\bigl((|z-2|^2-1)^2+i\bigr)(z-2).
$$
It defines a vector field on the surface because the derivatives of the transitions are identities. With $a=\operatorname{Re}z-2$, $b=\operatorname{Im}z$, and $q=(a^2+b^2-1)^2$, its components are $qa-b$ and $qb+a$. Lean checked the two coordinate expansions. An integral curve projects to a solution of $z'=F(z)$, and a continuous lift of such a solution is an integral curve because the projection is the local coordinate at each point.

For any solution, $s=|z-2|^2$ satisfies $s'=2s(s-1)^2$ by differentiating the sum of the squares of the two coordinates. If the solution is periodic and avoids $2$, then $s>0$. It is nondecreasing by the differential equation, and periodicity makes it constant. Hence $s'=0$ implies $s=1$. The equation on that circle is $(z-2)'=i(z-2)$. Differentiating $(z-2)e^{-it}$ shows it is constant, and $|z(0)-2|=1$ makes its value $e^{i\theta}$ for some $\theta$. Thus the projected image is the entire circle traced by $z_*(t)=2+e^{it}$.

The circle lies in the right half-plane and avoids $2$. For each $k\in\mathbb Z$, take the lift $w_k(t)=\log z_*(t)+2\pi i k$, using the principal logarithm. It is continuous, $2\pi$-periodic and nonconstant, as seen also from its projection. Since $z_*'=i(z_*-2)=F(z_*)$, the lift is an integral curve. Let $U_k$ be the strip $|\operatorname{Im}w-2\pi k|<\pi$ with the preimage of $2$ removed. It is open and contains the whole lifted orbit. A periodic curve wholly within $U_k$ projects to a periodic solution avoiding $2$ and therefore onto the same circle. The exponential is injective on the strip, so its orbit image agrees with the image of $w_k$. This proves isolation. The strips for distinct $k$ are disjoint, and the lifted orbit images give infinitely many limit cycles.

## Lean statements

`OMA.S_mo_500613.main` states the proposed finiteness, and `OMA.disproof` gives the affine surface and field above. `AffineCycleCover.radial_one_of_periodic` forces the projected radius, `AffineCycleCover.range_of_rotation` identifies its image, and `AffineCycleCover.cycle_limit` and `AffineCycleCover.cycle_injective` verify isolation and distinctness. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-500613/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-500613/proof.lean).
