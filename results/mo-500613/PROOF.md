# Infinitely many limit cycles on a real affine surface

Use the complex plane as the covering surface, with projection $z=e^w$ onto the punctured complex plane. The local branches of this projection give affine coordinates on the covering surface: wherever the coordinates of two such charts overlap, the transition is the identity. This is a connected real affine surface of dimension two.

In the $z$-coordinate consider the real polynomial vector field
$$
X(z)=\bigl((|z-2|^2-1)^2+i\bigr)(z-2).
$$
It lifts to the covering surface and is polynomial in the indicated affine coordinates. Along a projected integral curve the quantity $s=|z-2|^2$ satisfies $s'=2s(s-1)^2$. If the curve is periodic, then $s$ is constant because it is nondecreasing. Its only possible constant values are zero and one. The value zero gives the equilibrium $z=2$. At $s=1$, the equation becomes $z'=i(z-2)$, whose orbit is the circle $|z-2|=1$.

That circle lies in the right half-plane, where a branch of the logarithm exists. Each logarithm branch obtained by adding $2\pi i k$, $k\in\mathbb Z$, gives a distinct periodic lift of the circle. An open neighborhood of each lift can be chosen inside a single projection chart and away from the equilibrium. Every periodic orbit lying in that neighborhood projects onto the same circle, and injectivity in the chart forces it to be the original lift. The lifts are thus infinitely many distinct limit cycles. [Original MathOverflow problem](https://mathoverflow.net/questions/500613)
