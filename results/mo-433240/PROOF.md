# Smoothness of a $C^1$ pseudo-Riemannian isometry

A $C^1$ self-isometry of a smooth pseudo-Riemannian metric on a closed manifold is smooth. The checked formulation uses a compact real manifold without boundary and a smooth field of symmetric nondegenerate forms, with arbitrary signature. The official LeftToSolve checker verified the argument in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/433240)

## Recovering the second derivative in coordinates

Work in charts with source and target metrics $G,H$, so the isometry equation is $H_{F(x)}(DF_x u,DF_x v)=G_x(u,v)$. At a chosen point make a linear coordinate change on the target so that $F(0)=0$ and $DF_0=I$. The metrics at zero then agree in a constant nondegenerate form $B$. The expected Hessian $J$ at zero is the difference of the two Christoffel forms, with the target one evaluated after transporting the coordinates. The Koszul formula gives

$$
2B(J(x,u),u)=DG_0[x](u,u)-DH_0[x](u,u).
$$

Here the Christoffel forms are calculated from the smooth metrics. No differentiability of $DF$ is used in this identity. Put $T(x)=F(x)-J(x,x)/2$. Taylor expansion of the metric equation, using $DF_x\to I$, gives

$$
B(DT_xu,DT_xu)-B(u,u)=o(\|x\|)\|u\|^2
$$

uniformly in $u$ after factoring out $\|u\|^2$. The terms of first order in the metrics cancel against the derivative of the subtracted quadratic by the displayed identity.

Write $B(u,v)=\langle u,Kv\rangle$ with $K$ symmetric and invertible for a Euclidean inner product. Define $P_\pm(x)=(x+T(x)\pm K(T(x)-x))/2$. Both derivatives at zero are the identity. Expanding squares shows that $\|DP_+(x)u\|^2-\|DP_-(x)u\|^2$ is the distortion of $B$ above. The maps are locally invertible and locally bi-Lipschitz. On balls of radius of order $r$, the derivatives of the transition $P_-\circ P_+^{-1}$ and its inverse therefore distort Euclidean lengths by a factor $1+o(r)$. Integrate each derivative bound along the straight chord in its own coordinates; the chords and their inverse images stay within a fixed multiple of the ball of radius $r$. For $x,y$ within distance $r$ from zero this gives

$$
\|P_+(x)-P_+(y)\|^2-\|P_-(x)-P_-(y)\|^2=o(r^3).
$$

Polarize the estimates for the chords from $0$, $tv$ and $-tv$ to $tw$. Their combination shows that the difference between $\langle P_+(tv)+P_+(-tv),P_+(tw)\rangle$ and the analogous expression for the minus sign is $o(t^3)$. Since $P_\pm(tw)=tw+o(t)$, its leading expression is $t\langle K(T(tv)+T(-tv)),w\rangle$. The error here is bounded by $o(t)\|T(tv)+T(-tv)\|$ uniformly for a finite basis of anchors $w$. Invertibility of $K$ lets this error be absorbed, giving $T(tv)+T(-tv)=o(t^2)$. Hence the centered second difference of $F$ tends to $J(v,v)$.

## From centered differences to smoothness

Undoing the linear coordinate changes gives this limit at every point, in every direction, for the continuous symmetric form

$$
J_x(u,v)=DF_x\Gamma_G(x)(u,v)-\Gamma_H(F(x))(DF_xu,DF_xv).
$$

Along any line, subtract a twice-integrated antiderivative of the continuous proposed second derivative. The remaining scalar component has zero centered second derivative. It is affine: adding a small strictly convex quadratic rules out an interior maximum above the chord, and the same argument for its negative gives equality after sending the quadratic coefficient to zero. Consequently the line restriction has the proposed ordinary second derivatives. Equivalently, in distributions, the directional second derivatives of $F$ are $J_x(v,v)$. Polarization gives the mixed derivatives, which are continuous. Integrating the continuous derivatives, or mollifying on smaller coordinate balls, gives $F\in C^2$ and $D^2F=J$ classically. The displayed equation now expresses the second derivatives smoothly in $x,F,DF$. Repeated differentiation upgrades $F$ to $C^k$ for every $k$, proving smoothness in each chart.
