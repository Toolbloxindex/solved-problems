# The heat flow can have a first-order exterior $L^2$ contribution

For the heat equation on $\mathbb R$, take the initial datum $u_0=1_{[-1,0]}$ and its closed essential support $E=[-1,0]$. The exterior norm $\|u(t)\|_{L^2(E^c)}/t$ does not tend to zero as $t\downarrow0$. This disproves the proposed statement for all dimensions and exponents, using dimension one and $p=2$. The official LeftToSolve checker verified the estimate in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/145067)

The datum is nonnegative and lies in $L^1\cap L^2$. Its heat evolution is

$$
u(t,x)=\int_{-1}^0 (4\pi t)^{-1/2}\exp\!\left(-\frac{(x-y)^2}{4t}\right)\,dy.
$$

Take $0<t\le1$ and $0<x\le t$. On the interval $-t\le y\le0$, we have $0\le x-y\le2t$, so the exponential is at least $e^{-t}\ge e^{-1}$. Integrating just on this subinterval gives the pointwise lower bound $u(t,x)\ge c\sqrt t$ with $c=e^{-1}/\sqrt{4\pi}>0$. The interval $(0,t]$ lies in $E^c$ and has length $t$. Therefore

$$
\|u(t)\|_{L^2(E^c)}^2\ge c^2t^2,
\qquad
\frac{\|u(t)\|_{L^2(E^c)}}t\ge c.
$$

The lower bound holds for every sufficiently small positive time and excludes the asserted zero limit.
