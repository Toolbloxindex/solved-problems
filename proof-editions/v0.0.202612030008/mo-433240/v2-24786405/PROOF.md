# Every $C^1$ pseudo-Riemannian self-isometry of a compact manifold is smooth

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/433240) (2022).

**Theorem.** Let $M$ be a compact Hausdorff, second-countable smooth real manifold without boundary, with a smooth field $g$ of symmetric nondegenerate bilinear forms of arbitrary signature. If a $C^1$ diffeomorphism $F:M\to M$ satisfies $F^*g=g$, then $F$ is smooth.

## Proof

### Recovering the second derivative in coordinates

Work in charts with source and target metrics $G,H$, so the isometry equation is $H_{F(x)}(DF_x u,DF_x v)=G_x(u,v)$. At a chosen point make a linear coordinate change on the target so that $F(0)=0$ and $DF_0=I$. The metrics at zero then agree in a constant nondegenerate form $B$. The expected Hessian $J$ at zero is the difference of the two Christoffel forms, with the target one evaluated after transporting the coordinates. The Koszul formula gives

$$
2B(J(x,u),u)=DG_0[x](u,u)-DH_0[x](u,u).
$$

Here the Christoffel forms are calculated from the smooth metrics. No differentiability of $DF$ is used in this identity. Put $T(x)=F(x)-J(x,x)/2$. Taylor expansion of the metric equation, using $DF_x\to I$, gives

$$
B(DT_xu,DT_xu)-B(u,u)=o(\|x\|)\|u\|^2
$$

uniformly in $u$ after factoring out $\|u\|^2$. The terms of first order in the metrics cancel against the derivative of the subtracted quadratic by the displayed identity.

Write $B(u,v)=\langle u,Kv\rangle$ with $K$ symmetric and invertible for a Euclidean inner product. Define $P_\pm(x)=(x+T(x)\pm K(T(x)-x))/2$. Both derivatives at zero are the identity. Expanding squares shows that $\|DP_+(x)u\|^2-\|DP_-(x)u\|^2$ is the distortion of $B$ above. The maps are locally invertible and locally bi-Lipschitz. On balls of radius of order $r$, the derivatives of the transition $P_-\circ P_+^{-1}$ and its inverse therefore distort Euclidean lengths by a factor $1+o(r)$. Integrate each derivative bound along the straight chord in its own coordinates. The two maps and their inverses are locally Lipschitz and fix zero, so these chords and their inverse images stay within a fixed multiple of the ball of radius $r$. For $x,y$ within distance $r$ from zero this gives

$$
\|P_+(x)-P_+(y)\|^2-\|P_-(x)-P_-(y)\|^2=o(r^3).
$$

Polarize the estimates for the chords from $0$, $tv$ and $-tv$ to $tw$. Their combination shows that the difference between $\langle P_+(tv)+P_+(-tv),P_+(tw)\rangle$ and the analogous expression for the minus sign is $o(t^3)$. Since $P_\pm(tw)=tw+o(t)$, its leading expression is $t\langle K(T(tv)+T(-tv)),w\rangle$. The error here is bounded by $o(t)\|T(tv)+T(-tv)\|$ uniformly for a finite basis of anchors $w$. Invertibility of $K$ lets this error be absorbed, giving $T(tv)+T(-tv)=o(t^2)$. Hence the centered second difference of $F$ tends to $J(v,v)$.

### From centered differences to smoothness

Undoing the linear coordinate changes gives this limit at every point, in every direction, for the continuous symmetric form

$$
J_x(u,v)=DF_x\Gamma_G(x)(u,v)-\Gamma_H(F(x))(DF_xu,DF_xv).
$$

Along any line, integrate the continuous proposed second derivative twice and subtract the result. Each remaining scalar component has zero centered second derivative. Adding a strictly convex quadratic of arbitrarily small coefficient makes the centered second derivative positive and rules out an interior maximum above the chord between any two endpoints. Applying the same argument to the negative and sending the quadratic coefficient to zero proves that the remainder is affine. Thus the restriction to every line has the ordinary second derivative $J_x(v,v)$ in its line direction $v$. Integration by parts on lines gives the same distributional identity in the chart. Polarization yields the mixed derivatives. On a smaller coordinate ball, mollifications of $F$ and $DF$ converge locally uniformly to $F$ and $DF$, and the mollified Hessians converge locally uniformly to $J$ by continuity. Integrating the Hessians along line segments and passing to the limit then gives $F\in C^2$ with $D^2F=J$. The displayed equation now expresses the second derivatives smoothly in $x,F,DF$. Repeated differentiation upgrades $F$ to $C^k$ for every $k$, proving smoothness in each chart.

## Lean statements

- `OMA.S_mo_433240.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-433240/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-433240/proof.lean).
