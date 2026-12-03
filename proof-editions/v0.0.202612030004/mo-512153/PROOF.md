# A continuous one-parameter group of smooth diffeomorphisms has a smooth generator

Let $A_t$ be a continuous one-parameter group in the compact-open topology on the smooth diffeomorphisms of a compact, finite-dimensional smooth manifold without boundary. The action $(t,x)\mapsto A_t(x)$ is jointly continuous because evaluation is continuous for the compact-open topology here.

We first obtain continuity of the spatial derivatives in time. Fix a tangent vector at $x$ and take a smooth cutoff of a target coordinate chart around a point of the orbit. On an open interval where the orbit stays in the chart, the coordinate components of the transported tangent vector are pointwise limits of continuous functions of time, given by difference quotients in the fixed initial tangent direction. A Baire-one function on that interval has a continuity point. The group law for the tangent maps transports continuity at that time to every time, by composing with a fixed smooth tangent map and translating time.

The corresponding tangent action is jointly continuous. More generally, for a separately continuous real action on a metrizable space, fix $x$ and a positive tolerance $\epsilon$. The closed sets of times for which all points within $1/n$ of $x$ have images within $\epsilon$ of the image of $x$ cover the real line. The union of their interiors is dense by the Baire category theorem. Intersect these open dense unions for a sequence of tolerances tending to zero. At a resulting time the action is jointly continuous at $x$, by the uniform distance bounds and continuity of the orbit at $x$. The group law then gives joint continuity at every time. Applying the same argument to each iterated tangent action gives joint continuity of all spatial derivatives in local coordinates.

Fix $x$ and choose a smooth coordinate map $f$ near $x$ extended using a cutoff as a map to Euclidean space. For small $\epsilon>0$ define
$$
P(y)=\frac1\epsilon\int_0^\epsilon f(A_s(y))\,ds.
$$
The joint continuity of spatial derivatives allows differentiation under the integral at every order, so $P$ is smooth. As $\epsilon\to0$, its derivative at $x$ tends to the invertible derivative of $f$ at $x$. Choose $\epsilon$ giving an invertible derivative and use the inverse function theorem to make $P$ a local coordinate near $x$.

By the group law the average $P(A_t(y))$ is an integral over the interval $[t,t+\epsilon]$, and its derivative at $t=0$ is $(f(A_\epsilon(y))-f(y))/\epsilon$. Inverting the local coordinate therefore gives the orbit derivative at zero, with coordinate vector
$$
(DP_y)^{-1}\frac{f(A_\epsilon(y))-f(y)}{\epsilon}.
$$
This vector field is smooth near $x$. The local fields agree because they all equal the derivative of the orbit at time zero. Finally $A_{t+h}(x)=A_h(A_t(x))$, so the derivative at every time is the generator evaluated at $A_t(x)$. This identifies all the orbits as integral curves of the same smooth vector field. [Original MathOverflow problem](https://mathoverflow.net/questions/512153)
