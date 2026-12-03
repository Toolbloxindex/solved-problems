# A nowhere-zero smooth plane field that cannot belong to a flat orthonormal frame

## Source and exact scope

Ali Taghavi asked whether a smooth nowhere-zero field on an open subset of the plane can always be completed to an orthonormal frame for a flat metric on that set. Here a metric is a smooth field of symmetric positive-definite forms, and flat means locally the pullback of the Euclidean metric by a smooth coordinate diffeomorphism. [MathOverflow 278166 (2017)](https://mathoverflow.net/questions/278166).

**Counterexample.** There is an open subset $U\subseteq\mathbb R^2$ and a smooth nowhere-zero field $X$ on $U$ such that no smooth nowhere-zero field $Y$ and flat Riemannian metric $g$ on $U$ make $g(X,X)=g(Y,Y)=1$ and $g(X,Y)=0$ throughout $U$.

## Proof

Take $U=\mathbb C\setminus\{0\}$ and $X(z)=(|z|^2+|z|^{-2})iz$, smooth and nowhere zero. Suppose a flat metric $g$ makes $X$ a unit field. Pull it back along $P(r,t)=e^{r+it}$ to $\mathbb R^2$. The angular derivative of $P$ is $w(r)X(P(r,t))$ with $w(r)=(e^{2r}+e^{-2r})^{-1}$. In particular $w>0$ and tends to zero as $r\to\pm\infty$.

### Integrating the flat coordinates

Set $a=g(X(P),P)$ and $b=g(P,P)$, with the metric evaluated at $P$ and the vector $P$ viewed as the radial derivative. Since $X(P),P$ are independent and $X$ has length one, $b-a^2>0$. Put $A=a-i\sqrt{b-a^2}$, a smooth $2\pi$-periodic function of $t$. In any local Euclidean chart pulled back to the cover, its derivative vectors in the $r,t$ directions have squared norms $b,w^2$ and inner product $aw$. Choose the chart orientation to make their determinant positive, conjugating the complex coordinate if needed. Locally its angular derivative is $w e^{i\theta}$ for a smooth real phase $\theta$, by a local argument on the unit circle. Its radial derivative is then $Ae^{i\theta}$, as those norms, inner product and determinant determine its component along and perpendicular to the angular vector.

Equality of mixed partials of the chart gives $w'+iw\theta_r=A_t+iA\theta_t$. Taking real and imaginary parts yields
$$
\beta=\theta_t=\frac{\operatorname{Re} A_t-w'}{\operatorname{Im} A},
\qquad \alpha=\theta_r=\frac{\operatorname{Im} A_t+(\operatorname{Re} A)\beta}{w}.
$$
The global smooth functions $\alpha,\beta$ have $\partial_t\alpha=\partial_r\beta$ by the local phases. On the whole plane they have a common potential $\theta$, since a smooth closed one-form on a convex open set has a primitive. By the same mixed-partial identity, $Ae^{i\theta}\,dr+we^{i\theta}\,dt$ is closed and hence has a complex-valued primitive $F$. Thus $F_r=Ae^{i\theta}$ and $F_t=we^{i\theta}$. In particular $\det(F_r,F_t)=-w\operatorname{Im}A>0$.

The two derivatives of $\theta$ are periodic, so $\theta(r,t+2\pi)-\theta(r,t)$ is a constant $\delta$. Hence both derivatives of $F(r,t+2\pi)$ are obtained by multiplying those of $F(r,t)$ by $u=e^{i\delta}$. It follows that $F(r,t+2\pi)=uF(r,t)+v$ for a fixed complex $v$.

### A signed integral that cannot increase between two zero limits

The norm of the angular derivative is $w(r)$, so the displacement between $t=0$ and any $t\in[0,2\pi]$ is at most $2\pi w(r)$. If $u=1$ this forces $v=0$, since the displacement tends to zero at either end. Otherwise translate $F$ by its monodromy center $v/(1-u)$ so that $F(r,t+2\pi)=uF(r,t)$ in either case.

Define
$$
J(r)=\int_0^{2\pi}\det(F(r,t),F_t(r,t))\,dt .
$$
If $u\ne1$, the angular displacement bound gives $|F(r,0)|\le2\pi w(r)/|u-1|$. Adding the bound from $0$ to $t$ shows that $|F(r,t)|$ is at most a fixed constant times $w(r)$. If $u=1$, the integral is unchanged by subtracting $F(r,0)$ inside the first slot, since the integral of $F_t$ is zero. Its first slot then obeys the same type of bound. In both cases $\lvert J(r)\rvert\le C w(r)^2$, by $|\det(v_1,v_2)|\le |v_1||v_2|$. Thus both end limits are zero.

Differentiation under the finite integral and integration by parts give
$$
J'(r)=2\int_0^{2\pi}\det(F_r(r,t),F_t(r,t))\,dt>0.
$$
The boundary terms cancel because $F$ and $F_r$ at $t=2\pi$ are both their values at $t=0$ multiplied by the same unit $u$, which preserves determinants. The resulting strictly increasing function cannot have both end limits zero. This disproves existence of a flat metric even with the unit condition on $X$ alone, and hence disproves the required frame.

## Lean statements

`OMA.S_mo_278166.main` states the frame assertion and `OMA.disproof` supplies the punctured-plane field. `S65Charts.chart_coframe` gives the local derivative expressions, `S65Develop.developing` constructs $F$ and its period relation, and `S65Mo278166.no_short_ends` gives the signed-integral contradiction. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-278166/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-278166/proof.lean).
