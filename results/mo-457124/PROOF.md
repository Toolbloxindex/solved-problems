# A counterexample to preservation of image area under uniform limits on the unit disk

## Source and exact scope

The problem asks whether preservation of Lebesgue measure of images survives uniform convergence of injective, differentiable maps on the open Euclidean unit ball. The catalogue credits Tian LAN for the problem. The claim below uses the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6). [MathOverflow problem](https://mathoverflow.net/questions/457124)

Write $X_n=\mathbb R^n$ in coordinates indexed by $0,\ldots,n-1$, with product Lebesgue measure $\mu_n$, and let $B_1^{(n)}=\{x\in X_n:\sum_{i=0}^{n-1}x_i^2<1\}$. A set is Lebesgue measurable here if it is measurable in the completion of the Borel measure. A map preserves image volume on the ball if every Lebesgue measurable subset of the ball has a Lebesgue measurable image of the same measure. Uniform convergence can be measured with the maximum norm, since it is equivalent to the Euclidean norm in each fixed finite dimension.

The claim gives a counterexample in some positive dimension. The maps are defined on the whole coordinate space, with the hypotheses on the sequence and the uniform convergence required on the open ball. Each approximating map is one-to-one and differentiable there and sends every Lebesgue measurable subset of the ball to a measurable image of equal volume. The construction works in dimension two, where the limit sends a line segment of area zero to a compact image containing a square of positive area. This answers the problem in the negative.

**Counterexample.** There exist a natural number $n>0$, a sequence $(u_k)_{k\in\mathbb N}$ of maps $X_n\to X_n$, and a map $f:X_n\to X_n$ such that every $u_k$ is injective and differentiable over $\mathbb R$ on $B_1^{(n)}$ and preserves image volume there. The sequence converges uniformly to $f$ on $B_1^{(n)}$, and $f$ fails to preserve image volume there.

## Proof

### Area-preserving maps and their limit

Work first in $\mathbb R\times\mathbb R$ with product Lebesgue measure and distance given by the maximum of the two coordinate distances. For $d>0$ define
$$
w_d(x)=-2d\cos\!\left(2\pi\frac{x}{d/2}\right),
\qquad
T_d(x,y)=(y+w_d(x),x).
$$
The wave is differentiable by the chain rule, and $|w_d(x)|\le 2d$ since $|\cos t|\le 1$. The map $T_d$ is differentiable and has the differentiable inverse $(a,b)\mapsto(b,a-w_d(b))$, as substitution into the two formulas shows.

The map $T_d$ first shears by $(x,y)\mapsto(x,y+w_d(x))$ and then swaps the coordinates. For a Borel set $E$ in the plane, write $E_x=\{y:(x,y)\in E\}$. The vertical section at $x$ of the shear's inverse image is the translate $E_x-w_d(x)$, which has the same one-dimensional Lebesgue measure as $E_x$. Both sets in the plane are Borel since the shear is continuous and $E$ is Borel. The product-measure formula integrates these section measures over $x$ and gives equality of the two areas. The coordinate swap preserves the product of two identical Lebesgue measures, so $T_d$ is measure-preserving.

For any measure-preserving measurable bijection with measurable inverse, the inverse also preserves measure. Indeed, a Borel set in the domain has Borel image, and applying preimage preservation to that image gives equality of measures. A measure-preserving map pulls back completed measurable sets to completed measurable sets of the same measure. To see this, sandwich a completed measurable set between Borel sets whose difference is null and pull back the two Borel sets. Applying this observation to the inverse proves that the original bijection preserves completed measurability and measure of images.

Set $d_k=\frac14(\frac14)^k$ for $k\ge 0$, and define
$$
M_0=\mathrm{id},
\qquad
M_{k+1}=T_{d_k/2}\circ T_{d_k}\circ M_k.
$$
Each $M_k$ is a differentiable measure-preserving bijection with measurable inverse by composition, starting from the identity. It therefore preserves the area of images of all completed measurable sets. For any $(x,y)$, the displacement under two consecutive maps is
$$
T_{d/2}(T_d(x,y))-(x,y)=\bigl(w_{d/2}(y+w_d(x)),w_d(x)\bigr).
$$
The absolute values of its coordinates are bounded by $d$ and $2d$, respectively. In particular, $\operatorname{dist}(M_{k+1}(z),M_k(z))\le 2d_k$ for every $z$ in the plane.

Since $d_k$ is geometric with ratio $1/4$, the series $\sum_{k\ge 0}2d_k$ converges and $d_k\to 0$. The bound on successive displacements makes $(M_k(z))$ Cauchy for each $z$, and completeness gives a limit $F(z)$. Since $2d_i\le 3(d_i-d_{i+1})$, summing the successive bounds and applying the triangle inequality gives, for every $k,j\ge 0$,
$$
\operatorname{dist}(M_{k+j}(z),M_k(z))
\le 3(d_k-d_{k+j}).
$$
Letting $j\to\infty$ yields $\operatorname{dist}(F(z),M_k(z))\le 3d_k$. This bound is independent of $z$, so convergence is uniform on the whole plane. As a uniform limit of continuous maps, $F$ is continuous.

### Crossings at successively smaller scales

Let $I=[-1/2,1/2]$. For a continuous curve $g:\mathbb R\to\mathbb R\times\mathbb R$, a center $p=(p_x,p_y)$, and $d>0$, say that $g$ crosses at $p$ at scale $d$ if there are $a\le b$ in $I$ such that
$$
g_x(a)\le p_x-d,\qquad p_x+d\le g_x(b),\qquad
p_y-d\le g_y(t)\le p_y+d\quad(a\le t\le b).
$$

We first show how to restrict a continuous real-valued function to a given range during a crossing. Suppose $h$ is continuous on $[a,b]$ and $h(a)\le l<r\le h(b)$. Let $e$ be the first time in $[a,b]$ at which $h(e)=r$, and let $c$ be the last time in $[a,e]$ at which $h(c)=l$. These times exist because the intermediate value theorem makes the respective level sets nonempty and continuity makes them closed in compact intervals. If $h(t)<l$ anywhere on $[c,e]$, the intermediate value theorem between $t$ and $e$ gives another time with value $l$ strictly after $c$. If $h(t)>r$ there, the same theorem between $a$ and $t$ gives a time with value $r$ strictly before $e$. Thus $h([c,e])\subseteq[l,r]$, with endpoint values $l,r$ in that order.

For every $x\in\mathbb R$ there are ordered points $l<r$ in $[x-d/2,x+d/2]$ with $w_d(l)=-2d$ and $w_d(r)=2d$. To construct them put $q=d/2$, $m=\lfloor x/q\rfloor$, $l=mq$, and $r=l+q/2$. The floor inequalities give $l\le x<l+q$, which places both points in $[x-q,x+q]$. The cosine arguments are $2\pi m$ and $2\pi m+\pi$, giving the stated values by periodicity and the half-period identity.

Suppose $g$ crosses at $p$ at scale $d$. Take the preceding $l,r$ with $x=p_x$. The crossing bounds give $g_x(a)\le l<r\le g_x(b)$, so the restriction argument applies to $g_x$ on $[a,b]$. On the resulting interval $[c,e]$, the second coordinate of $T_d\circ g$ is $g_x$ and stays in $[p_x-d/2,p_x+d/2]$. At $c$ the first coordinate is $g_y(c)-2d\le p_y-d$, and at $e$ it is $g_y(e)+2d\ge p_y+d$. The new curve thus crosses at $(p_y,p_x)$ at scale $d/2$.

Let $S=I\times\{0\}$ and $Q=[-1/4,1/4]\times[-1/4,1/4]$. For each $p\in Q$ the curve $t\mapsto M_0(t,0)$ crosses at $p$ at scale $d_0=1/4$ using $a=-1/2$ and $b=1/2$. Indeed, $p_x-1/4\ge-1/2$, $p_x+1/4\le 1/2$, and the vertical strip contains $0$. If $t\mapsto M_k(t,0)$ crosses at $p$ at scale $d_k$, apply the crossing step first with $d_k$ and then with $d_k/2$. The curves are continuous by differentiability, both scales are positive, and the two swaps return the center to $p$. This proves by induction that $t\mapsto M_k(t,0)$ crosses at $p$ at scale $d_k$ for every $k$, since the new scale is $d_k/4=d_{k+1}$.

### The image of the null segment

Fix $p\in Q$. For each $k$ use the crossing interval for $t\mapsto M_k(t,0)$. Its first coordinate reaches $p_x$ by the intermediate value theorem, since the endpoint values bracket $p_x$. At a parameter where it does so, the strip condition puts the second coordinate within $d_k$ of $p_y$. Thus there is a point $z_k\in S$ with $\operatorname{dist}(p,M_k(z_k))\le d_k$. The uniform bound gives
$$
\operatorname{dist}(p,F(z_k))\le d_k+3d_k=4d_k.
$$
Since $d_k\to 0$, this puts $p$ in the closure of $F(S)$. The segment $S$ is compact as a product of a closed bounded interval and a singleton. Its continuous image $F(S)$ is compact and hence closed, so $Q\subseteq F(S)$.

The segment lies inside the open Euclidean unit ball because $x^2+0^2\le 1/4<1$ for $x\in I$. The product-measure formula gives $S$ area zero, since its second factor is a singleton. The same formula gives $Q$ area $(1/2)^2=1/4>0$, using the lengths of its two intervals. The image $F(S)$ is Borel by compactness, and its area is at least that of $Q$ by monotonicity. Hence it has strictly greater area than $S$.

Finally take $n=2$. The coordinate identification $C:X_2\to\mathbb R\times\mathbb R$, $C(x)=(x_0,x_1)$, and its inverse are continuous linear maps and therefore differentiable. The inverse is 1-Lipschitz for the maximum norms, since each coordinate distance is bounded by the maximum of the two planar coordinate distances. The identification carries the two-coordinate product Lebesgue measure to the product of the two one-dimensional Lebesgue measures. Under $C$ the squared coordinate sum is $x_0^2+x_1^2$. Consequently $u_k=C^{-1}\circ M_k\circ C$ and $f=C^{-1}\circ F\circ C$ satisfy the injectivity, differentiability, image-volume, and uniform convergence requirements on $B_1^{(2)}$. The set $C^{-1}(S)$ lies in that ball, has measure zero, and its image under $f$ is compact and contains the positive-measure set $C^{-1}(Q)$. This witnesses the required failure of image-volume preservation.

## Lean statements

- `OMA.S_mo_457124.Space` is the coordinate space, `OMA.S_mo_457124.unitBall` defines the ball by the squared coordinate sum, and `OMA.S_mo_457124.PreservesImageVolume` requires both completed measurability and equality of volume for images of measurable subsets of the ball.
- `OMA.S_mo_457124.main` states the existence of the counterexample in a positive dimension. `OMA.solution` proves that proposition with dimension two.
- `Mo457124.wave` and `Mo457124.turn` define the oscillation and the shear followed by a swap. `Mo457124.turnDiff` proves differentiability, `Mo457124.turnEquiv` gives the measurable inverse, `Mo457124.turnVolume` proves preservation of measure, and `Mo457124.imageVolume` passes from preservation of preimage measure to preservation of image volume.
- `Mo457124.scale` and `Mo457124.maps` define the scales and the iterates. `Mo457124.mapsDiff` and `Mo457124.mapsVolume` give differentiability and preservation of measure. `Mo457124.twiceDist`, `Mo457124.mapsDist`, `Mo457124.mapsTail`, and `Mo457124.mapsLimit` give the displacement and tail estimates and the uniform limit.
- `Mo457124.Crosses` defines the crossing condition. `Mo457124.restrictCrossing`, `Mo457124.waveExtrema`, and `Mo457124.turnCrosses` give the interval restriction, the wave extrema, and the crossing step. `Mo457124.mapsCrosses` propagates crossings, `Mo457124.mapsNear` gives the distance bound for points of the square, and `Mo457124.coversSquare` proves that the limiting image contains the square.
- `Mo457124.coordinates` identifies the two coordinate models, with volume preservation in `Mo457124.coordinatesVolume`, differentiability in `Mo457124.coordinatesDiff` and `Mo457124.coordinatesSymmDiff`, and distance control in `Mo457124.coordinatesSymmBound`. `Mo457124.segmentInBall`, `Mo457124.segmentNull`, and `Mo457124.squarePositive` establish the ball inclusion and the two measure facts.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
