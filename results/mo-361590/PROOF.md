# Existence of minimum enclosing semidisks, sectors and circular segments

## Source and exact scope

In MathOverflow problem 361590, Nandakumar R asks for efficient algorithms to find a smallest enclosing semidisk and to minimize area and perimeter separately for enclosing circular sectors and circular segments. The input is a finite set of planar points in general position. The problem also mentions higher-dimensional and inscribed-container variants. The formal statement is from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @strickvl). [MathOverflow problem 361590](https://mathoverflow.net/questions/361590)

This theorem is a supporting result for the planar enclosing part of the problem. A smallest enclosing semidisk can be centered on the hull boundary for any nonempty finite planar input, including a collinear set. The boundary of an enclosing half-plane can pass through a point precisely when the point lies outside the hull's interior. For inputs containing a noncollinear triple, the four sector and segment objectives attain their minima. The encoded objectives also attain their minima at every truncation order. Certificates exist at every precision, and each certified pose satisfies the stated relative cost guarantee. The theorem also bounds the degree of the aperture polynomial at every truncation order. These conclusions concern existence and comparison over real poses. The source asks how to find the minimizing containers efficiently.

A semidisk is the intersection of a closed disk of radius $r\ge 0$ centered at $c$ with a closed half-plane whose boundary passes through $c$. Write $H=\operatorname{conv}(S)$ for the convex hull and $\rho_S(c)=\max_{x\in S}\|x-c\|$ for the radius required at $c$. Minimizing radius also minimizes semidisk area and perimeter, since these are $\pi r^2/2$ and $(\pi+2)r$.

For sectors and segments, a pose $p=(c,u,r,t)$ is regular if $c,u\in\mathbb R^2$, $\|u\|=1$, $r\ge 0$, $t\ge 0$ and $t^2+2t\le 1$. Put $\theta=16\arctan t$ and $u^\perp=(-u_2,u_1)$. For an input point $x$, let
$$
X=u\cdot(x-c),\qquad Y=u^\perp\cdot(x-c),\qquad D=X^2+Y^2.
$$
Containment requires $D\le r^2$ in either shape. For a segment the additional requirement is $r\cos(\theta/2)\le X$, which cuts the disk by a chord. For a sector it is $\sqrt D\cos(\theta/2)\le X$, which selects the directions within half the aperture of the axis and includes the center. A pose is feasible for its shape if it is regular and contains every point of $S$. The aperture ranges from zero to $2\pi$.

An objective label specifies the shape and the quantity to minimize. The geometric cost used for label $a$, written $C_a(p)$, is the product of a scale $\lambda_a(p)$ and the corresponding factor below.

| Label | Scale $\lambda_a(p)$ | Factor |
| --- | --- | --- |
| Sector area | $r^2/2$ | $\theta$ |
| Sector perimeter | $r$ | $2+\theta$ |
| Segment area | $r^2/2$ | $\theta-\sin\theta$ |
| Segment perimeter | $r$ | $\theta+2\sin(\theta/2)$ |

For a requested label $s$, a pair $(a,p)$ is allowed when $a=s$, or when $s$ is sector perimeter, $a$ is segment perimeter and $t^2+2t=1$. At this full-turn endpoint both shapes are the disk. The sector label charges $r(2+2\pi)$ and the segment label charges $2\pi r$. Allowing both labels gives the full disk its ordinary perimeter in the geometric minimization.

For the encoding, define polynomials $B_n,J_n\in\mathbb Z[t]$ by
$$
(B_0,J_0)=(1,0),\qquad
(B_{n+1},J_{n+1})=((1-t^2)B_n-2tJ_n,\ 2tB_n+(1-t^2)J_n).
$$
Write $h_n=(1+t^2)^n$. Encoded feasibility requires an allowed pair, a regular pose and, for each $x\in S$, the disk inequality $D\le r^2$ together with the following test. For a segment the test is $rB_4(t)\le Xh_4$. For a sector, set $z=Xh_4$ and $q=B_4(t)$ and require
$$
(q\ge 0\ \land\ z\ge 0\ \land\ q^2D\le z^2)
\quad\lor\quad
(q\le 0\ \land\ (z\ge 0\ \lor\ z^2\le q^2D)).
$$
For $k\in\mathbb N$ (including zero), put
$$
A_k(t)=16\sum_{i=0}^{2k}\frac{(-1)^it^{2i+1}}{2i+1},
\qquad e_k=16(1/16)^k.
$$
The encoded value $V_{k,a}(p)$ uses the same scale as $C_a(p)$, replaces the additive aperture $\theta$ in each factor by $A_k(t)$, and replaces $\sin\theta$ and $\sin(\theta/2)$ by $J_8(t)/h_8$ and $J_4(t)/h_4$, respectively. These values are rational expressions with positive denominators, so their comparisons can be expressed by polynomial inequalities. A certificate at precision $b\in\mathbb N$ is an encoded-feasible pair $(a,p)$ satisfying
$$
V_{b+2,a}(p)\le(1+e_{b+2})V_{b+2,a'}(p')
$$
for every encoded-feasible pair $(a',p')$ for the same request and input. This defining comparison quantifies over real poses.

**Theorem.** The following hold.

1. For every nonempty finite $S\subset\mathbb R^2$ there exists $c_*\in\partial H$ such that a semidisk of radius $\rho_S(c_*)$ centered at $c_*$ contains $S$. For every $c\in\mathbb R^2$ and $r\in\mathbb R$, if a closed half-plane with boundary through $c$ contains $S$ and $\|x-c\|\le r$ for every $x\in S$, then $\rho_S(c_*)\le r$.
2. For every nonempty finite $S\subset\mathbb R^2$ and every $c\in\mathbb R^2$, there exists a nonzero $v\in\mathbb R^2$ with $v\cdot(x-c)\le 0$ for every $x\in S$ if and only if $c\notin\operatorname{int}H$.
3. For each requested label $s$ and every finite $S\subset\mathbb R^2$ containing points $x_0,x_1,x_2$ with $\det(x_1-x_0,x_2-x_0)\ne 0$, there is an allowed, feasible pair $(a,p)$ such that $C_a(p)\le C_{a'}(p')$ for every allowed, feasible pair $(a',p')$.
4. For every $k\in\mathbb N$, each requested label $s$ and every such $S$, there is an encoded-feasible pair $(a,p)$ such that $V_{k,a}(p)\le V_{k,a'}(p')$ for every encoded-feasible pair $(a',p')$.
5. For each requested label $s$, every such $S$ and every $b\in\mathbb N$, a certificate exists. Every certificate $(a,p)$ at that precision is allowed and feasible, and $C_a(p)\le(1+2^{-b})C_{a'}(p')$ for every allowed, feasible pair $(a',p')$.
6. For every $k\in\mathbb N$, the natural degree of the rational polynomial $A_k$ is at most $4k+1$.

## Proof

### Semidisk centers

The hull $H$ is nonempty, compact and convex because $S$ is finite and nonempty. For any $c$, the continuous distance to $c$ attains a minimum on $H$, at some $d$. The nearest-point characterization for a convex set in a real inner-product space gives
$$
(c-d)\cdot(x-d)\le 0\qquad (x\in H).
$$
Here the minimizing distance is the infimum of $\|c-x\|$ over $H$, as required by the characterization. The inequality follows geometrically by testing the squared distance along the segment from $d$ to $x$ and taking the right derivative at $d$.

If a nonzero $v$ gives an enclosing half-plane through $c$, convexity puts all of $H$ in that half-plane. Every open ball centered at $c$ contains points of the form $c+\varepsilon v$ with $\varepsilon>0$, which lie on the other side. Thus $c$ is outside the interior of $H$. For the converse, first suppose $c\notin H$. Use a nearest point $d$ as above. The nonzero vector $v=c-d$ has
$$
v\cdot(x-c)=(c-d)\cdot(x-d)-\|c-d\|^2\le 0 .
$$
If $c\in H$ but $c\notin\operatorname{int}H$ and $H$ has nonempty interior, geometric Hahn–Banach separation applies to the convex hull and the convex singleton $\{c\}$, which is disjoint from the interior of the hull. It supplies a nonzero continuous linear functional with $f(x)\le f(c)$ on $H$. The real inner-product representation of $f$ gives the required $v$. If $c\in H$ and $H$ has empty interior, its affine span is proper by the finite-dimensional interior criterion for convex sets. A nonzero vector perpendicular to the span's direction space exists and has $v\cdot(x-c)=0$ for all $x\in H$.

Every center outside the interior can be moved to the boundary without increasing any distance to $H$. For $c\in H$ take the same center, which is already on the boundary. For $c\notin H$ take its nearest point $d$. The projection inequality gives a half-plane through $d$ with normal $c-d$, so the forward implication above puts $d$ on the boundary. Also,
$$
\|c-x\|^2=\|c-d\|^2+\|x-d\|^2-2(c-d)\cdot(x-d)\ge\|x-d\|^2 .
$$
The boundary is compact as a closed subset of the compact hull. It is nonempty because $H$ is a proper subset of the plane and a point outside it projects to its boundary. The triangle inequality gives $|\rho_S(c)-\rho_S(d)|\le\|c-d\|$, so $\rho_S$ attains a minimum on this boundary. The minimizing center admits a half-plane by the characterization just proved, and the disk of radius $\rho_S$ contains $S$. Any competing semidisk has a center outside the interior and can be moved to the boundary by the distance comparison. Its radius is therefore at least the boundary minimum.

### Aperture and cost bounds

Regularity gives $0\le t\le 1/2$. The arctangent addition formula applies since $t^2<1$ and gives
$$
2\arctan t=\arctan\frac{2t}{1-t^2}.
$$
The fraction lies in $[0,1]$ by $t^2+2t\le 1$. Since arctangent is strictly increasing with $\arctan 1=\pi/4$, we have $0\le\theta\le2\pi$ with equality at the upper end exactly when $t^2+2t=1$. The upper endpoint is attained at $t=\sqrt2-1$. Continuity gives the full aperture interval.

On $[0,1/2]$ the derivative of $\arctan t$ lies between $1/2$ and $1$. Comparing with the linear functions through zero by derivative monotonicity gives $8t\le\theta\le16t$. Every cost factor is at least $t^3$. For the two sector factors and the segment perimeter factor this follows from $\theta\ge 8t$, $t^3\le t$ and $\sin(\theta/2)\ge0$. For segment area, $z-\sin z$ is nondecreasing since $1-\cos z\ge0$, and $4t\le\theta$. Mathlib's cubic lower bound for sine, together with $t^3\le t$, gives $\sin t\ge t/2$ on this interval, with the case $t=0$ given by equality. Since $0\le 2t\le1<\pi/2$, we have $\cos(2t)\ge0$. The inequality $\sin(2t)\le2t$ and the double-angle formulas now give
$$
4t-\sin(4t)\ge 4t(1-\cos(2t))=8t\sin^2 t\ge 2t^3.
$$
In particular $\theta-\sin\theta\ge t^3$.

### Positive width and bounded sublevel sets

Fix a noncollinear triple $x_0,x_1,x_2\in S$. Let $\Delta=\det(x_1-x_0,x_2-x_0)$ and $K=1+\|x_1-x_0\|_1+\|x_2-x_0\|_1$, where $\|z\|_1=|z_1|+|z_2|$. In the coordinates $(X,Y)$ the determinant is unchanged because the change of axes has determinant $1$. The transverse coordinate differences from $x_0$ to $x_1$ and $x_2$ have absolute value at most $K$, since the components of a unit axis have absolute value at most $1$. If $L$ bounds the absolute axial differences between all pairs in $S$, the two terms in the determinant have absolute value at most $LK$ each. Thus $w=|\Delta|/(2K)>0$ is a lower bound for the width in every unit direction.

Write $\gamma=\cos(\theta/2)$. The cosine double-angle identity and $|\sin z|\le|z|$ imply
$$
1-\gamma=2\sin^2(\theta/4)\le32t^2.
$$
In a feasible segment each axial coordinate lies between $r\gamma$ and $r$, giving axial width at most $32rt^2$. For a feasible sector, put $W=\sqrt D$, so $|Y|\le W\le r$. When $\gamma\ge0$, the inequality $W\gamma\le X$ can be squared, giving
$$
Y^2\le W^2(1-\gamma^2)\le64r^2t^2,
$$
using $1-\gamma^2\le2(1-\gamma)$. When $\gamma<0$, the bound on $1-\gamma$ gives $32t^2>1$ and hence $8t\ge1$. In that case $|Y|\le r\le8rt$ as well. The width in the transverse direction is therefore at most $16rt$. Applying the positive width bound in the axial or transverse direction as appropriate, with $d=w/32>0$, gives $d\le rt^2$ for feasible segments and $d\le rt$ for feasible sectors. In both cases the positive lower bound forces $r>0$ and $t>0$.

For a feasible pose with cost at most $M$, these inequalities give the following bounds on $r$.

- For sector area, $dr\le r^2t\le r^2\theta\le 2M$.
- For sector perimeter, $2r\le r(2+\theta)\le M$.
- For segment area, $r d^3\le r(rt^2)^3=(r^2t^3)^2\le(2M)^2$. The last step uses the segment area factor bound and nonnegativity before squaring.
- For segment perimeter, $rd\le r^2t^2=(rt)^2\le M^2$, since $rt\le r(\theta+2\sin(\theta/2))\le M$.

Dividing by the respective positive constants gives a uniform radius bound for each objective at a fixed cost threshold.

### Attainment of minima

A feasible full disk for each label has center $(0,0)$, axis $(1,0)$, parameter $t=\sqrt2-1$ and radius $\sum_{x\in S}(|x_1|+|x_2|)$. Its radius bounds each $\|x\|$. Since $\cos(\theta/2)=-1$ at this parameter and $|X|\le\sqrt D\le r$, both containment tests hold. This supplies a feasible starting pose for the requested label and also for the extra full-disk label when minimizing sector perimeter.

Fix a requested label $s$ and an allowed label $a$ with a feasible starting pose $p_0$. Let $F$ be any continuous function of the pose coordinates that is at least $C_a$ on feasible poses. Consider allowed, feasible poses for $a$ with $F(p)\le F(p_0)$. This set contains $p_0$ and is closed in the space of six real pose coordinates. The regularity conditions, any full-turn equality, the containment conditions for each point and the sublevel inequality are closed equalities or inequalities between continuous functions. In particular $D$ is a sum of squares and the square root in the sector condition is continuous there. The cost bound just proved bounds the radius on this set because $C_a(p)\le F(p_0)$. Fix any $y\in S$, which exists by noncollinearity. The disk condition gives $\|y-c\|\le r$ and bounds each center coordinate by $|y_i|+r$. The axis coordinates and $t$ are already bounded by regularity.

By the finite-dimensional closed-and-bounded compactness theorem, $F$ attains its minimum on this nonempty sublevel set. Every feasible allowed pose outside it has $F(p)>F(p_0)$, so the minimum is global for that label. Take $F=C_a$, which is continuous by its formula. For a sector perimeter request compare the two attained minima and take the smaller one. Every other request has one label. This proves geometric attainment.

### Exact encoding and relative error

The double-angle formulas at $\arctan t$ give $\cos(2\arctan t)=(1-t^2)/(1+t^2)$ and $\sin(2\arctan t)=2t/(1+t^2)$. Starting with $(B_0,J_0)$, the recurrence and the trigonometric addition formulas therefore give
$$
B_n(t)=h_n\cos(2n\arctan t),\qquad
J_n(t)=h_n\sin(2n\arctan t).
$$
In particular $B_4/h_4=\cos(\theta/2)$, with the stated sine ratios as well. Because $h_4>0$, the segment encoding is equivalent to segment containment. For the sector encoding set $v=q\sqrt D$. Then $v^2=q^2D$. If $q>0$, $v\ge0$ and $v\le z$ requires $z\ge0$ and is then equivalent to $v^2\le z^2$. If $q<0$, $v\le0$, so $v\le z$ holds for $z\ge0$, and for $z<0$ it is equivalent to $z^2\le v^2$. If $q=0$, the displayed test reduces to $z\ge0$. Thus the test is exactly $q\sqrt D\le z$, and dividing by $h_4$ recovers sector containment. Encoded feasibility is equivalent to being allowed and feasible.

Termwise differentiation and the finite geometric sum with ratio $-t^2$ give
$$
A_k'(t)=16\frac{1+t^{4k+2}}{1+t^2},\qquad
(A_k-\theta)'(t)=\frac{16t^{4k+2}}{1+t^2}.
$$
On $[0,\infty)$ this last derivative is nonnegative and at most the derivative of $16t^{4k+3}$. Both $A_k-\theta$ and $16t^{4k+3}$ vanish at zero. Applying derivative monotonicity to the difference and to its upper bound minus the difference gives $0\le A_k-\theta\le16t^{4k+3}$. For a regular pose,
$$
16t^{4k+3}=16(t^4)^k t^3\le e_k t^3.
$$
The exact sine ratios imply $V_{k,a}=C_a+\lambda_a(A_k-\theta)$. Since $\lambda_a\ge0$ and each cost factor is at least $t^3$, we get
$$
0\le C_a\le V_{k,a}\le(1+e_k)C_a .
$$
The value $V_{k,a}$ is continuous in the pose coordinates. It also dominates the geometric cost on feasible poses, so the previous sublevel argument applies with $F=V_{k,a}$, including the comparison of the two allowed labels for sector perimeter. Exact feasibility equivalence gives attainment for the encoded problem.

An encoded minimizer at order $b+2$ is a certificate, since every encoded competitor has nonnegative value and $1+e_{b+2}\ge1$. Conversely, for a certificate and any allowed, feasible competitor, feasibility equivalence, the defining comparison and the value bounds give
$$
C_a(p)\le V_{b+2,a}(p)\le (1+e_{b+2})V_{b+2,a'}(p')
\le (1+e_{b+2})^2C_{a'}(p').
$$
Here $0\le e_{b+2}=(1/16)(1/16)^b\le 2^{-b}/16\le1$. Consequently $(1+e_{b+2})^2\le 1+3e_{b+2}\le1+2^{-b}$. Multiplication by the nonnegative competing cost gives the claimed relative bound. Finally, every exponent in $A_k$ is $2i+1\le4k+1$, so all higher coefficients vanish and the natural degree has the stated bound.

## Lean statements

- `OMA.S_mo_361590.main` states the six conclusions above. `OMA.solution` proves that conjunction. [Lean statement](statement.lean) · [Lean proof](proof.lean)
- `mo361590_oriented` characterizes the admissible half-plane centers. `mo361590_semidisk` gives a minimizing semidisk center on the hull boundary.
- `mo361590_width` gives a uniform positive width bound for a noncollinear input. `mo361590_radius_bound` bounds feasible radii on cost sublevel sets. `mo361590_min_fixed` gives attainment for a fixed label and a continuous objective dominating geometric cost when an allowed feasible pose exists. `mo361590_min_any` gives attainment across the allowed labels.
- `mo361590_poly_feasible` equates encoded feasibility with allowed geometric feasibility. `mo361590_eval_gap` bounds the aperture error, and `mo361590_value_bounds` bounds encoded values relative to geometric costs. `mo361590_poly_min` gives attainment for every truncation order.
- `mo361590_certificate` gives existence and the geometric cost guarantee at each precision. `mo361590_degree` bounds the natural degree of the aperture polynomial.
