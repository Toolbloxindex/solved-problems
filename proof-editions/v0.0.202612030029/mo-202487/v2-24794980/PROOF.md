# A counterexample to the Hopf link criterion at Gauss linking number $-1$

## Source and exact scope

The source problem asks for an analytic way to tell whether two round circles in $\mathbb R^3$ form a Hopf link. In the upstream statement credited to @max-otc, the proposed test says that Gauss linking number of magnitude one forces a pair of disjoint smooth embedded closed curves to be ambient isotopic to the standard Hopf link. The checked pair consists of a trefoil and a round circle, so the disproof applies to the broader smooth-curve criterion. [MathOverflow problem](https://mathoverflow.net/questions/202487)

A curve here is a $2\pi$-periodic smooth map $\gamma\colon\mathbb R\to\mathbb R^3$, injective on $[0,2\pi)$ and with $\gamma'(s)\ne0$ for every $s\in\mathbb R$. For a pair with disjoint images, the convention for the Gauss linking integral is

$$
\operatorname{lk}(\gamma_1,\gamma_2)=
\frac{1}{4\pi}\int_0^{2\pi}\int_0^{2\pi}
\frac{(\gamma_1(s)-\gamma_2(t))\cdot(\gamma_1'(s)\times\gamma_2'(t))}
     {|\gamma_1(s)-\gamma_2(t)|^3}\,dt\,ds,
$$

Here $|\cdot|$ is the Euclidean norm. The ordered standard Hopf link consists of the circle $C_1$ given by $x^2+y^2=1$, $z=0$, followed by the circle $C_2$ given by $(x-1)^2+z^2=1$, $y=0$.

**Counterexample.** There exist two curves $\gamma_1,\gamma_2$ as defined above, with disjoint images and $\operatorname{lk}(\gamma_1,\gamma_2)\in\{1,-1\}$, for which the required ambient isotopy fails to exist. The required family $(H_u)_{u\in\mathbb R}$ consists of homeomorphisms of $\mathbb R^3$ with $H_0=\mathrm{id}$. Both $(u,p)\mapsto H_u(p)$ and $(u,p)\mapsto H_u^{-1}(p)$ must be continuous on $[0,1]\times\mathbb R^3$, and the endpoint must satisfy $H_1(\gamma_1(\mathbb R))=C_1$ and $H_1(\gamma_2(\mathbb R))=C_2$. The pair below has linking number $-1$, and no homeomorphism of $\mathbb R^3$ carries its first component onto $C_1$.

## Proof

### The two curves

Set $D(s)=5-4\cos(3s)$, $\rho(s)=3/D(s)$ and $h(s)=4\sin(3s)/D(s)$. Take

$$
A(s)=(\rho(s)\cos(2s),\rho(s)\sin(2s),h(s)),
\qquad B(t)=(3+\cos t,0,\sin t).
$$

Since $D\ge1$, the coordinate formulas are smooth and $\rho>0$. Both maps are $2\pi$-periodic by the periods of sine and cosine. The derivative $B'=(-\sin t,0,\cos t)$ has length one. By the product rule, the scalar product of the first two coordinates of $A'$ with $(-\sin(2s),\cos(2s))$ is $2\rho(s)>0$, so $A'$ never vanishes.

Equal values of $B$ give equal sines and cosines of the parameters, which forces equality on $[0,2\pi)$. For $A$, equal values first give equal positive radii by taking the norm of the first two coordinates. Dividing those coordinates by the radius gives the same sine and cosine of twice the parameters. Equality of radii gives equality of the denominators and hence the cosines of three times the parameters. The heights then give the corresponding sines. The angle subtraction formulas at $3s-2s$ recover the sine and cosine of $s$. In each use of this uniqueness on $[0,2\pi)$, the difference of the parameters lies in $(-2\pi,2\pi)$ and has cosine one, so it is zero.

If $A(s)=B(t)$, the second coordinate forces $\sin(2s)=0$. Since $B_x(t)\ge2$ and $\rho(s)>0$, the first coordinate then gives $\cos(2s)=1$. The triple-angle formula gives $\cos(6s)=1$ and the double-angle formula gives $\cos^2(3s)=1$. Thus $h(s)=0$, which also forces $\sin t=0$. The four cases $(\cos(3s),\cos t)\in\{1,-1\}^2$ were machine-checked by comparing the first coordinates. For the cases $(1,1),(1,-1),(-1,1),(-1,-1)$ the respective comparisons are $3$ with $4$, $3$ with $2$, $1/3$ with $4$, and $1/3$ with $2$. All four fail, proving disjointness.

### The Gauss integral

Write $(X,Y,Z)=A(s)-B(t)$ and $r=(X^2+Y^2+Z^2)^{1/2}>0$. The coordinate $Y$ depends only on $s$. Use $(u,v,w)=A'(s)$ and $(a,0,b)=-B'(t)$, and define

$$
d=ub-wa,\qquad n=Xb-Za,\qquad m=Xw-Zu.
$$

Expanding the dot and cross products gives the unnormalized Gauss integrand $J=(Yd-vn)/r^3$. For a fixed sign $q\in\{1,-1\}$ and on a strip where $qY\ge0$, put

$$
L=r(r+qY),\qquad P=n/L,\qquad Q=m/L.
$$

Here $L>0$. On that strip the differentiation and algebra in the checked proof give

$$
\partial_sP-\partial_tQ=qJ.
$$

Indeed, the chain rule gives $r_s=(Xu+Yv+Zw)/r$ and $r_t=(Xa+Zb)/r$. Also $n_s=d$, $m_t=-d$, $L_s=(2r+qY)r_s+qrv$, and $L_t=(2r+qY)r_t$. The quotient rule therefore gives $(2dL-nL_s+mL_t)/L^2$ for the derivative difference. Multiplying its numerator by $r$ and using

$$
n(Xu+Zw)-m(Xa+Zb)=(X^2+Z^2)d
$$

This gives

$$
2dr^2(r+qY)-(2r+qY)\bigl((r^2-Y^2)d+Yvn\bigr)-qr^2vn
=q(Yd-vn)(r+qY)^2.
$$

The last equality follows by expanding and using $q^2=1$. Dividing by $rL^2$ yields the identity.

Let $[\alpha,\beta]$ be such a strip in the $s$ variable. The formulas for $J$, $\partial_s P$ and $\partial_t Q$ are continuous on $[\alpha,\beta]\times[0,2\pi]$ because the curves and their derivatives are continuous and the denominators stay positive. Thus the integrals on this compact rectangle are integrable, and Fubini's theorem applies. For fixed $s$, the fundamental theorem of calculus gives $Q(s,2\pi)-Q(s,0)=0$ for the integral of $\partial_tQ$, since $Q$ depends on $t$ only through $B(t)$. For $\partial_sP$, interchange the order and integrate in $s$ first. The same theorem gives

$$
q\int_\alpha^\beta\int_0^{2\pi}J(s,t)\,dt\,ds
=\int_0^{2\pi}P(\beta,t)\,dt-\int_0^{2\pi}P(\alpha,t)\,dt .
$$

At an endpoint with $Y=0$, one has $P=(XZ_t-ZX_t)/(X^2+Z^2)$ for either choice of $q$. If $A(s)=(3,0,0)$ then $X=-\cos t$, $Z=-\sin t$, so numerator and denominator both equal one and the boundary integral is $2\pi$. If instead $A_x(s)<2$, then $X<0$ throughout the $t$ interval. The chain and quotient rules identify $P$ with the derivative in $t$ of $\arctan(Z/X)$. The derivative is continuous and the endpoint values of $\arctan(Z/X)$ are equal by periodicity of $B$, so the boundary integral is zero.

Use $T_k=k\pi/2$ for $k=0,1,2,3,4$. On the interval $[T_k,T_{k+1}]$ with $k\in\{0,1,2,3\}$, take $q=(-1)^k$. Then $qY=\rho(s)\sin(2s-k\pi)\ge0$, since $2s-k\pi\in[0,\pi]$. All five endpoints have $Y=0$. At $T_0$ and $T_4$, $A=(3,0,0)$ by evaluation at zero and periodicity. At $T_1$ and $T_3$ the first coordinate is $-\rho<0$, and at $T_2$ it is $1/3$ since $\cos(3\pi)=-1$. Lean checks $k=1\lor k=2\lor k=3$ at each interior index $k=1,2,3$ and evaluates $(-1)^k$ as $1,-1,1,-1$ for $k=0,1,2,3$. The five boundary integrals in order are $2\pi,0,0,0,2\pi$. Substitution into the strip identity gives the four integrals of $J$ as $-2\pi,0,0,-2\pi$ in order. Continuity gives integrability on the full rectangle, so the four adjacent integrals add to $-4\pi$. Dividing by $4\pi$ proves $\operatorname{lk}(A,B)=-1$.

### The complement obstruction

We distinguish the first component from $C_1$ using based loops in their complements after one-point compactification. Put

$$
S^3=\{(U,V)\in\mathbb C^2:|U|^2+|V|^2=1\},\qquad N=(0,1).
$$

For $p=(x,y,z)$ and $M=x^2+y^2+z^2$, the map from $\mathbb R^3$ onto $S^3\setminus\{N\}$ is

$$
\sigma(p)=\left(\frac{2(x+iy)}{M+1},\frac{M-1+2iz}{M+1}\right).
$$

The squared moduli sum to one since $4M+(M-1)^2=(M+1)^2$, and the real part of the second coordinate is less than one. The inverse sends $(U,V)$ to $(\Re U,\Im U,\Im V)/(1-\Re V)$. Its denominator is nonzero away from $N$ by the sphere equation. The squared length of the inverse is $(1+\Re V)/(1-\Re V)$ by the same equation, which verifies the two inverse formulas by substitution. Both maps are continuous. The compact Hausdorff sphere, with the point $N$ added to the image of this embedding, realizes the one-point compactification. In fact, a neighborhood of $N$ has compact complement, and a compact subset of the punctured sphere is closed in the sphere. A homeomorphism of $\mathbb R^3$ extends to this compactification by fixing the added point, since it and its inverse take compact sets to compact sets.

The inverse formula gives

$$
\sigma(A(s))=\left(\frac35e^{2is},\frac45e^{3is}\right).
$$

Call this image curve $K$. It is the $(2,3)$ torus knot, the trefoil. Its points are precisely the sphere points satisfying

$$
\left(\frac53U\right)^3=\left(\frac54V\right)^2.
$$

The parametrization satisfies the equation. Conversely, put $u=5U/3$ and $v=5V/4$. The equation gives $|u|^3=|v|^2$, and the sphere equation is then $9|u|^2/25+16|u|^3/25=1$. The left side is strictly increasing for $|u|\ge0$ and equals one at $|u|=1$, so $|u|=|v|=1$. By the surjectivity of the complex exponential parametrization of the unit circle, write $v/u=e^{is}$. Its square is $u$ and its cube is $v$ by $u^3=v^2$. This gives the asserted parametrization. The formula for $\sigma$ also gives $\sigma(C_1)=\{(U,V)\in S^3:V=0\}$, since vanishing of the second coordinate is equivalent to $M=1$ and $z=0$.

#### A covering of the trefoil complement

Use the polynomial map $F\colon\mathbb C^2\to\mathbb C^2$ given by

$$
F(U,W)=\left(U,\frac25(5UW-W^3)\right)
$$

Over $(U,V)$ the fibre consists of the points $(U,W)$ where $W$ is a root of the monic cubic $W^3-5UW+5V/2$. Each fibre has at most three points and is nonempty by the fundamental theorem of algebra. The map is continuous and proper. Indeed, a nonempty compact target set has a bound $R\ge0$ on $|U|$ and $|V|$. Every preimage satisfies $|W|^3\le5R|W|+5R/2$ by the triangle inequality. If $|W|>1+8R$, then $|W|^3\ge |W|^2>(1+8R)|W|\ge 5R|W|+5R/2$, a contradiction. Thus the preimage is closed and bounded in $\mathbb C^2$ and hence compact. The empty target set also has compact preimage. Properness implies that $F$ is closed here.

The derivative sends an increment $(\xi,\eta)$ to

$$
\left(\xi,2W\xi+\frac25(5U-3W^2)\eta\right).
$$

If the second diagonal coefficient vanishes, then $U=3W^2/5$ and the image has $V=4W^3/5$. These values satisfy $(5U/3)^3=(5V/4)^2$. Thus wherever the image avoids that equation the derivative is invertible, with inverse obtained by solving its second coordinate for $\eta$. The polynomial has a continuous derivative, so the inverse function theorem gives a local homeomorphism there.

At a target where the equation fails, choose disjoint open neighborhoods of the fibre points on which $F$ is a homeomorphism onto an open set. Intersect their images and remove the image of the complement of the chosen neighborhoods. The resulting target neighborhood is open by closedness of $F$, and its preimage consists of one copy in each chosen neighborhood. This is the covering-map argument used in Lean. Restricting the target to $S^3\setminus K$ and the domain to its preimage gives the covering used below.

#### Two loops that do not commute

For this covering, lifting a path from a specified fibre point gives a unique lift. Its endpoint defines a bijection of the initial fibre onto the terminal fibre. This bijection depends only on the homotopy class relative to endpoints. Concatenation applies the bijections in traversal order, and reversal gives the inverse. These are the path-lifting and monodromy results for coverings used in Lean.

Take the following loops in $S^3\setminus K$, parametrized by $t\in[0,1]$.

$$
\lambda(t)=(e^{2\pi it},0),\qquad \mu(t)=(0,i e^{2\pi it}),
$$

Their base points are $a_0=(1,0)$ and $b_0=(0,i)$, respectively. Each satisfies the sphere equation, and exactly one coordinate vanishes, so the equation for $K$ fails. For $\mu$, Lean checks $3\ne0$ in $\mathbb N$, which makes the cube of the first coordinate zero. The square on the other side is nonzero because the complex exponential never vanishes. Join $b_0$ to $a_0$ by the path $c(t)=(\sin(\pi t/2),i\cos(\pi t/2))$. It lies on the sphere. The left side of the equation for $K$ along this path is real and nonnegative, and the right side is real and nonpositive. Equality would require both to vanish, contradicting $\sin^2(\pi t/2)+\cos^2(\pi t/2)=1$.

A point over $a_0$ is specified by its root $W_0$ with $W_0^3=5W_0$. Along $\lambda$, the root $W(t)=W_0 e^{\pi it}$ satisfies $W(t)^3=5e^{2\pi it}W(t)$ and starts at $W_0$. It therefore gives the unique lift when paired with the first coordinate of the loop. Its endpoint root is $-W_0$. The root $0$ satisfies the fibre equation and is the only root equal to its negative, so it specifies the unique fixed point over $a_0$. Over $b_0$, the roots satisfy $W_0^3=-5i/2$ and are nonzero. The lift along $\mu$ has root $W(t)=W_0 e^{2\pi it/3}$, whose cube is $-(5i/2)e^{2\pi it}$. Its endpoint root differs from $W_0$ because $e^{2\pi i/3}\ne1$. Hence $\mu$ has no fixed fibre point.

Let $p$ be the loop that follows $c$, then $\lambda$, then $c$ in reverse. The bijection along $c$ identifies the fixed points of $p$ with those of $\lambda$. Thus the action of $p$ has a unique fixed point $e$ over $b_0$. Following $p$ then $\mu$ sends $e$ to the point obtained by lifting $\mu$ from $e$. Following $\mu$ then $p$ sends it to a different point, since $\mu$ moves $e$ and $p$ fixes only $e$. The two concatenations cannot be homotopic relative to endpoints.

#### Loops in the standard circle complement

In $S^3\setminus\sigma(C_1)$ the coordinate $V$ is nonzero. Use the continuous coordinate map

$$
(U,V)\longmapsto (U/|V|,V/|V|)\in\mathbb C\times S^1
$$

Its continuous inverse is $(u,v)\mapsto (u,v)/\sqrt{1+|u|^2}$. Indeed $|v|=1$ makes the inverse land on the sphere with nonzero second coordinate, and $1+|U|^2/|V|^2=1/|V|^2$ verifies the recovery of $(U,V)$. For a base point with coordinates $(u_0,v_0)$, combine $(u_1,v_1)$ and $(u_2,v_2)$ by taking $(u_1+u_2-u_0,v_1v_2/v_0)$ and mapping back to the complement. This defines a continuous commutative operation with the base point as its identity.

For two loops $f$ and $g$ based at that identity, apply the operation at each time $t$ to $f(\min(1,t/\ell))$ and $g(\max(0,(t+\ell-1)/\ell))$, with $\ell$ varying from $1/2$ to $1$. At $\ell=1/2$ the loops run in succession, giving their concatenation. At $\ell=1$ the result is their pointwise product. The endpoints stay fixed because both reparametrized paths remain based loops throughout. Commutativity identifies the final product with the product in reversed order, so either order of concatenation gives homotopic loops.

If a homeomorphism took the image of $A$ to $C_1$, its extension through the one-point compactification and the coordinates $\sigma$ would give a homeomorphism from $S^3\setminus K$ to $S^3\setminus\sigma(C_1)$. Applying it to the two loops based at $b_0$ and pulling the resulting homotopy back by its inverse would force the two concatenations to be homotopic. This contradicts their distinct lift endpoints. In particular no $H_1$ as required by the proposed criterion exists for $(A,B)$.

## Lean statements

- `OMA.S_mo_202487.lk` defines the ordered Gauss integral. `OMA.S_mo_202487.hopf₁` and `OMA.S_mo_202487.hopf₂` define the two target circles. `OMA.S_mo_202487.main` is the proposed universal implication, including the conditions on the homeomorphism family. [Lean statement](statement.lean)
- `MO202487.A` and `MO202487.B` define the witness curves. The lemmas `MO202487.A_smooth`, `MO202487.B_smooth`, `MO202487.A_per`, `MO202487.B_per`, `MO202487.A_inj`, `MO202487.B_inj`, `MO202487.A_deriv_ne`, `MO202487.B_deriv_ne`, and `MO202487.disj` establish their regularity and disjointness.
- `MO202487.gauge_identity` and `MO202487.flux` give the derivative identity and its integrated form. `MO202487.gauss_integral` proves that the linking number of the witnesses is $-1$.
- `MO202487.stereo_trefoil` identifies the stereographic image of $A$, and `MO202487.trefoil_range` characterizes that image by the complex equation. `MO202487.root_covering` establishes the cubic covering, `MO202487.knot_noncommuting` produces the two loops with nonhomotopic concatenations, and `MO202487.std_commuting` proves the opposite property in the standard circle complement. `MO202487.not_homeomorphic_knot` rules out an ambient homeomorphism carrying the image of $A$ onto the first standard circle.
- `OMA.disproof` negates the proposition stated by `OMA.S_mo_202487.main`. It applies that proposition to the witnesses and uses the resulting endpoint homeomorphism to contradict `MO202487.not_homeomorphic_knot`. [Lean proof](proof.lean)
