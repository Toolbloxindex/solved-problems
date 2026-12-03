# A smooth plane field that cannot be part of a flat orthonormal frame

On the punctured complex plane take
$$
X(z)=(|z|^2+|z|^{-2}),iz.
$$
Suppose a flat Riemannian metric made this field a unit vector everywhere. On the universal cover write $z=e^{r+i\theta}$. Then the norm of the angular vector is $w(r)=(e^{2r}+e^{-2r})^{-1}$, so a circle at fixed $r$ has length $2\pi w(r)$, tending to zero at both ends.

The lifted flat metric has an orientation-preserving developing map $F$ into the Euclidean plane. This follows by integrating the parallel oriented orthonormal coframe on the simply connected cover. The deck translation $\theta\mapsto\theta+2\pi$ acts on $F$ by a fixed orientation-preserving Euclidean isometry. The displacement of $F(r,0)$ under this isometry is bounded by the circle length. A nontrivial translation has constant positive displacement, so the isometry is the identity or a rotation about some center. In the rotation case choose that center for the origin.

Consider the signed integral
$$
A(r)=\frac12\int_0^{2\pi}\det(F(r,\theta),\partial_\theta F(r,\theta))\,d\theta .
$$
For a nonidentity rotation, the distance of $F(r,0)$ from the rotation center is bounded by a fixed multiple of the circle length, since rotation displacement is a fixed positive multiple of radius. The same bound, up to another constant, holds for all $F(r,\theta)$ by the length bound. Thus $A(r)\to0$ at both ends. In the identity case the curve closes, so subtracting $F(r,0)$ inside the determinant leaves the integral unchanged. The length bound then again gives $A(r)\to0$ at both ends.

Differentiation and integration by parts give
$$
A'(r)=\int_0^{2\pi}\det(\partial_r F,\partial_\theta F)\,d\theta>0.
$$
The boundary terms cancel because both vectors at the endpoints differ by the same rotation, or agree in the identity case. The integrand is positive because $F$ is an orientation-preserving local isometry. A strictly increasing function cannot have the same finite limit at both ends, giving a contradiction. Thus $X$ cannot be part of a global orthonormal frame for a flat metric. [Original MathOverflow problem](https://mathoverflow.net/questions/278166)
