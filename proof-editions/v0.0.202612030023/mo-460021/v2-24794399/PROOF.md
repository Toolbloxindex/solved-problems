# Longest circular arcs in convex polygons, with a chord approximation and a vertex-endpoint counterexample

## Source and exact scope

Nandakumar R's MathOverflow problem asks how to find the longest circular arc that can lie inside a given convex polygon. The statement formalized by @davidNbreslauer establishes existence and excludes strict major arcs as maximizers. Maximizing a chord score gives a partial answer to the search problem, with a relative loss in length that tends to zero as the chord count increases. The triangle example settles the vertex-endpoint question in the negative because neither endpoint of any longest arc in that triangle is a vertex. [MathOverflow problem 460021](https://mathoverflow.net/questions/460021)

The polygon convention is a bounded intersection of finitely many closed half-planes in $\mathbb R^2$ containing an open disk of positive radius. In Lean, boundedness means that all points $z$ of the region satisfy $|z|^2\le R^2$ for some real $R$. Write $e^\perp=(-e_2,e_1)$. An arc $A=(c,e,r,a)$ has center $c$, unit middle direction $e$, radius $r>0$, and half-angle $0<a\le\pi$ in radians. Its points and length are
$$
q_A(b)=c+r(\cos b\,e+\sin b\,e^\perp),\qquad -a\le b\le a,
\qquad \ell(A)=2ra.
$$
The endpoints are $q_A(a)$ and $q_A(-a)$, which coincide when $a=\pi$ and the arc is a full circle. An arc fits if all its points lie in the region $P$. The formal test for this is $c+ru\in P$ for every unit vector $u$ with $e\cdot u\ge\cos a$.

For an integer $m\ge 2$, define $T_0(t)=1$, $T_1(t)=t$, and $T_{j+2}(t)=2tT_{j+1}(t)-T_j(t)$ for $j\ge 0$. The admissible chord data for $P$ are tuples $B=(c,e,r,t,s)$ with
$$
|e|=1,\qquad r>0,\qquad s>0,\qquad
t^2+s^2=1,\qquad t\ge\cos(\pi/m),
$$
such that $c+ru\in P$ for every unit $u$ with $e\cdot u\ge T_m(t)$. The score is $S_m(B)=2mrs$. For fixed $m$ and a half-plane presentation of $P$, the score and the conditions are polynomial in the real variables, with a universal condition on the two coordinates of $u$ and with $\cos(\pi/m)$ a fixed real constant.

**Theorem.** For every natural number $n$ and every list of $n$ real triples $(\lambda_i,\mu_i,\nu_i)$, let $P$ consist of the points $z$ satisfying $\lambda_i z_1+\mu_i z_2\le\nu_i$ for every $i$. If $P$ is bounded and contains an open disk of positive radius, some fitting arc has maximum length among all fitting arcs, and every such maximizer has $a\le\pi/2$ or $a=\pi$. For every natural number $m\ge2$, there are admissible data $B=(c,e,r,t,s)$ maximizing $S_m$ over all admissible data for $P$, and a fitting arc $A=(c,e,r,a)$ with $\cos(a/m)=t$ and $\sin(a/m)=s$, such that
$$
\left(1-\frac{(\pi/m)^2}{6}\right)\ell(C)\le S_m(B)\le\ell(A)
\qquad\text{for every fitting arc }C.
$$
In the triangle $\Delta=\{(x,y): y\ge0,\ x+4y\le4,\ -x+4y\le4\}$, a longest fitting arc exists. Every longest fitting arc in $\Delta$ has $a<\pi$, and each of its two endpoints differs from each of the three vertices $(-4,0)$, $(4,0)$, and $(0,1)$.

## Proof

### A fitting arc with a diameter chord

First, the angle and dot-product tests for fitting agree. For unit $e$, the pair $e,e^\perp$ is an orthonormal basis. At angle $b$, the unit direction has dot product $\cos b$ with $e$. If $|b|\le a$, evenness and monotonicity of cosine on $[0,\pi]$ give $\cos b\ge\cos a$. Conversely, write a unit direction as $u=y e+x e^\perp$ with $y\ge\cos a$. Then $b_0=\arccos y$ lies in $[0,a]$, and $\sin b_0=\sqrt{1-y^2}=|x|$. Taking $b=b_0$ when $x\ge0$ and $b=-b_0$ otherwise gives $c+ru=q_A(b)$.

The half-plane inequalities define closed sets by continuity and are preserved by convex combinations. For the existence and approximation arguments, let $P$ be any closed convex set with the stated disk and bound. It is compact, since it is closed inside the coordinate box $[-|R|,|R|]^2$. The squared distance is continuous on the compact product $P\times P$, so it attains its maximum there. The disk centered at $o$ with radius $\rho>0$ provides two distinct points, for instance $o$ and $o+(\rho/2,0)$. Thus the diameter $D$ is positive. Take a pair attaining it and write the pair as $M\pm d e^\perp$, where $M$ is its midpoint, $d=D/2$, and $e$ is a unit normal. There is a point of $P$ off the line through the pair. One can use $o$ if it is off the line, and $o+(\rho/2)e$ if it is on the line. Choose the sign of $e$ so that this point is $W=M+X e^\perp+Y e$ with $Y>0$.

Set
$$
k=\frac{Y}{d+|X|},\qquad a=\arctan k,\qquad r=\frac d{\sin a},
\qquad c=M-r\cos a\,e .
$$
Here $0<a<\pi/2$, so both sine and cosine are positive. The endpoints are the diameter pair because $r\sin a=d$. To show the entire arc fits, let $x e^\perp+y e$ be any unit direction with $y\ge\cos a$. Then $|x|\le\sin a$, and
$$
(y-\cos a)(y+\cos a)=(\sin a-|x|)(\sin a+|x|).
$$
Using $y+\cos a\ge 2\cos a$ and $\sin a+|x|\le 2\sin a$ gives $0\le y-\cos a\le k(\sin a-|x|)$. Put $v=r(y-\cos a)/Y$. We have $v\ge0$ and $v(d+|X|)\le d-r|x|$, hence $|rx-vX|\le d(1-v)$. With $j=(rx-vX)/d$, the arc point is a convex combination of $M-d e^\perp$, $M+d e^\perp$, and $W$, with respective weights $(1-v-j)/2$, $(1-v+j)/2$, and $v$. These weights sum to one, are nonnegative, and give the required coordinates $rx$ and $r(y-\cos a)$ relative to $M$. The triangle lies in $P$ by convexity. Denote the resulting fitting arc by $A_0$. Its length exceeds $D=2r\sin a$ since $\sin a<a$ for $a>0$.

### Attainment above the diameter

For any fitting arc of radius $r$ and half-angle $a$, the distance between its points at angles $b$ and $-b$ is $2r\sin b\le D$ whenever $0\le b\le a$. This follows by subtracting their position vectors and using $a\le\pi$.

Fix a threshold $L>D$ and define $\delta=(L-D)/(2L)$ and $U=D/(2\sin\delta)$. We have $0<\delta<1/2<\pi$, so $U>0$. If a fitting arc has $r>U$, then $a<\delta$, since otherwise the chord at $b=\delta$ would exceed $D$. For $0<a<\delta$ we have $a^2/6\le\delta$. The real sine bound $\sin a>a-a^3/6$ for $a>0$ gives, for any such arc of length at least $L$,
$$
D\ge2r\sin a>(1-\delta)2ra\ge(1-\delta)L=(L+D)/2>D.
$$
Thus every fitting arc of length at least $L$ has radius at most $U$.

Consider a continuous objective $F(r,a)$ that vanishes when either variable is zero and satisfies $F(r,a)\le2ra$ on arcs. Suppose some fitting arc has value $L>D$. Every fitting arc with objective at least $L$ has radius at most $U$. Its center coordinates are bounded in absolute value by $|R|+U$, because its middle point $c+re$ belongs to $P$ and each coordinate of $e$ is bounded by one. Use the compact parameter box given by these center bounds, middle-direction coordinates in $[-1,1]$, $0\le r\le U$, and $0\le a\le\pi$. Within the box impose $|e|=1$ and
$$
c+r(\cos(ta)e+\sin(ta)e^\perp)\in P\qquad(-1\le t\le1).
$$
Each fixed $t$ gives the continuous preimage of a closed set, and the unit-direction condition is closed as well. Their intersection with the box is compact and contains the fitting arc of value $L$. The extreme value theorem gives a maximizer there. Its value is at least $L>0$, so $r>0$ and $a>0$. Since $ta$ ranges over $[-a,a]$, it is a fitting arc. All fitting arcs of value at least $L$ were included, so it maximizes $F$ among all fitting arcs. Taking $F(r,a)=2ra$ and using $A_0$ proves existence of a longest arc.

### Chord optimization and the uniform bound

For fixed $m\ge2$, the objective $F_m(r,a)=2mr\sin(a/m)$ is the sum of the lengths of the $m$ chords that divide the arc into equal angular pieces. It is continuous, vanishes at $r=0$ or $a=0$, and is at most $2ra$ by $\sin x\le x$ for $x\ge0$. The strict concavity of sine on $[0,\pi]$ gives $\sin(\lambda a)>\lambda\sin a$ for $0<a\le\pi$ and $0<\lambda<1$, by applying strict concavity to $0$ and $a$. With $\lambda=1/m$ and the diameter-chord arc $A_0$, this gives $F_m(A_0)>D$. The preceding compactness argument therefore also produces a fitting arc maximizing $F_m$.

The cosine addition and subtraction formulas give
$$
\cos((j+2)b)=2\cos b\,\cos((j+1)b)-\cos(jb).
$$
With the cases $j=0,1$ of $T_j(\cos b)=\cos(jb)$ as the initial values, the recurrence proves this identity for every $j$ by induction. A fitting arc gives admissible data by taking $t=\cos(a/m)$ and $s=\sin(a/m)$, since $0<a/m\le\pi/m<\pi$, and $T_m(t)=\cos a$. Conversely, for admissible data take $b=\arccos t$. The equality $t^2+s^2=1$ and $s>0$ give $t\in[-1,1]$, $\cos b=t$, and $\sin b=s>0$. Cosine's strict decrease on $[0,\pi]$ and the bound on $t$ give $0<b\le\pi/m$. With $a=mb$, the recurrence identity gives the fitting condition, and the resulting arc recovers the original data. Thus an $F_m$ maximizer gives score-maximizing data with a fitting lift.

For $b=a/m$, the bounds $b-b^3/6<\sin b\le b$ and $b^2\le(\pi/m)^2$ give
$$
\left(1-\frac{(\pi/m)^2}{6}\right)2ra\le 2mr\sin b\le2ra.
$$
Apply the lower bound to the chord data of any fitting arc $C$ and compare its score with the maximum. Apply the upper bound to the fitting lift $A$ of the maximizing data. This yields both inequalities in the theorem. Taking $C$ to be a longest arc shows that the recovered arc $A$ loses at most a fraction $(\pi/m)^2/6$ of the maximum length.

### Strict major arcs

Let a longest arc have $\pi/2<a<\pi$. Write $k=\cos a$, $\alpha=(1+k)/2$, and $\beta=(1-k)/2$. Convexity puts every $c+rw$ with $|w|\le1$ and $e\cdot w\ge k$ in $P$. Indeed, at the fixed projection $y=e\cdot w$, the unit vectors $ye\pm\sqrt{1-y^2}\,e^\perp$ satisfy the fitting test. Since the perpendicular coordinate of $w$ has magnitude at most $\sqrt{1-y^2}$, $w$ lies on the segment between them, including the case when the segment is a single point.

The circle of center $c+r\alpha e$ and radius $r\beta$ lies in this cap. Its normalized points are $w=\alpha e+\beta u$ with $|u|=1$. Here $\alpha\ge0$, $\beta>0$, and $\alpha+\beta=1$, so $|w|\le1$. Also $e\cdot u\ge-1$ by the orthonormal coordinates of $u$, and hence $e\cdot w\ge\alpha-\beta=k$. To compare lengths, put $x=a-\pi/2\in(0,\pi/2)$. Strict concavity between $0$ and $\pi/2$ gives $2x/\pi<\sin x=-k$. It follows that $2a<\pi(1-k)$, so the fitting full circle has length $2\pi r\beta>2ra$. This contradicts maximality and proves the angle restriction.

### The triangle with no vertex endpoints

The three inequalities for $\Delta$ are equivalent to $0\le y\le1$ and $|x|\le4(1-y)$. The horizontal section at height $y$ runs from $(-4(1-y),y)$ to $(4(1-y),y)$, giving the three stated vertices. The open disk of radius $1/4$ centered at $(0,1/2)$ lies inside, because $|x|\le1/4$ and $1/4\le y\le3/4$ there. Also $x^2+y^2\le17\le25$, so the bound holds with $R=5$. The existence proof therefore applies. For two points of $\Delta$, let $h$ be their absolute vertical separation. Then $0\le h\le1$ and their horizontal separation is at most $8-4h$, since the sum of their heights is at least $h$. The squared distance is at most $(8-4h)^2+h^2 =64-64h+17h^2\le64$. From the apex $(0,1)$ to any $(x,y)\in\Delta$, the squared distance is at most $17(1-y)^2\le17$.

Let $\theta=\arctan(1/4)$, so $0<\theta<\pi/2$, $\sin\theta=1/\sqrt{17}$ and $\cos\theta=4/\sqrt{17}$ by the trigonometric formulas for arctangent. Define
$$
g(t)=\sqrt{17}-4\cos t,\qquad f(t)=8t/g(t).
$$
Since $\sqrt{17}>4$ and $\cos t\le1$, we have $g(t)>0$. Also $g(\theta)=\sin\theta$. The function $t-\arctan t$ is continuous on $[0,1/4]$ with derivative $1-1/(1+t^2)>0$ on its interior, so it increases strictly there and $\theta<1/4$. The quotient rule gives
$$
f'(\theta)=\frac{8\sin\theta\,(1-4\theta)}{g(\theta)^2}>0 .
$$
Therefore there is an $a\in(\theta,\pi/2)$ with $f(a)>f(\theta)$. Otherwise all difference quotients to the right in that interval would be nonpositive, forcing the derivative to be nonpositive.

For this $a$, choose $r=4/g(a)$, $c=(0,-r\cos a)$, and $e=(0,1)$. A point on this arc has coordinates $(ru_1,r(u_2-\cos a))$ with $u_1^2+u_2^2=1$ and $u_2\ge\cos a$. Its height is nonnegative, and $\pm u_1+4u_2\le\sqrt{17}$, since $(\pm u_1+4u_2)^2=17-(\pm4u_1-u_2)^2$. Thus each of the two sloping half-plane expressions is at most $r(\sqrt{17}-4\cos a)=4$. This fitting competitor has length
$$
2ra=f(a)>f(\theta)=8\theta/\sin\theta\ge8 .
$$
Any fitting full circle has its top and bottom points at heights in $[0,1]$, so its diameter is at most one and its length at most $\pi<4$. Consequently every longest arc in $\Delta$ has $a<\pi$ and, by the angle restriction, $a\le\pi/2$.

Suppose an endpoint of such a maximizer is a base vertex $(4\varepsilon,0)$ with $\varepsilon=\pm1$. Let the endpoint be $q_A(\sigma a)$ for $\sigma=\pm1$. The unit direction $W$ of the chord to the other endpoint and the unit tangent $V$ pointing into the arc are
$$
W=-\sigma e^\perp,\qquad V=\sin a\,e-\sigma\cos a\,e^\perp .
$$
The chord has positive length $2r\sin a$. Since the other endpoint fits, its displacement from the vertex satisfies the two active half-plane inequalities for displacements $d$, namely $d_y\ge0$ and $\varepsilon d_x+4d_y\le0$. Dividing by the chord length gives these same inequalities for $W$. For $V$, differentiate the path $q_A(\sigma(a-t))$ at $t=0$, which gives $rV$. For $0<t<2a$ the path stays in $\Delta$, so the right difference quotients of the two active linear expressions $-y$ and $\varepsilon x+4y$ are nonpositive at the endpoint. Their limits give the inequalities for $V$ as $r>0$.

In coordinates $(d_x,d_y)\mapsto(-\varepsilon d_x,d_y)$, both directions lie in the wedge $x\ge4y\ge0$. For two vectors $(x,y),(u,v)$ in this wedge, each of $xv$ and $yu$ lies in $[0,xu/4]$. Hence $4|xv-yu|\le xu\le xu+yv$. The coordinate change preserves the dot product and absolute determinant. In the basis $e,e^\perp$, the dot product of $W,V$ is $\cos a$ and the absolute determinant is $\sin a$. The wedge inequality gives $4\sin a\le\cos a$, which implies $a\le\theta$. Indeed, if $a>\theta$, then $0<a-\theta<\pi$ and $\sqrt{17}\sin(a-\theta)=4\sin a-\cos a>0$.

For $0<a\le b\le\pi$, the same sine concavity used above gives $a\sin b\le b\sin a$, also including equality when $a=b$. In the base vertex case, use $b=\theta$ and the triangle diameter bound to obtain
$$
\ell(A)\le (2r\sin a)\frac{\theta}{\sin\theta}\le\frac{8\theta}{\sin\theta}.
$$
The fitting competitor exceeds this bound. In the apex case, the chord has length at most $\sqrt{17}$. Taking $b=\pi/2$ in the sine inequality gives $\ell(A)\le(\pi/2)\sqrt{17}$. Squaring gives $\sqrt{17}\le9/2$ since $17\le81/4$, and Mathlib's bound `pi_lt_d2` gives $\pi<32/9$. Thus $\ell(A)\le9\pi/4<8$, below the competitor's length. The endpoint arguments apply to each sign, completing the counterexample.

## Lean statements

- `OMA.S_mo_460021.main` states the polygon existence, angle restriction and chord optimization together with the triangle counterexample. Its definitions `CircularArc`, `Fits`, `Longest`, `admissible`, and `score` specify the angle, containment, and optimization conventions. [Lean statement](statement.lean)
- In `OMA.Mo460021`, `angle_cap` identifies the angular parametrization with the dot-product test, `diameter_pair` attains the diameter, and `diameter_bend` constructs the fitting arc with that chord. `upper_radius` gives the radius bound above the diameter, and `optimize` proves attainment for continuous objectives with the stated hypotheses.
- `cheb_cos_mul` gives the cosine identity. `chord_admissible` and `lift_chord` pass between fitting arcs and chord data, `score_bounds` compares score with length, and `optimize_arcs` proves attainment and the approximation guarantee. `cap_disk` extends fitting from the arc to its filled cap, and `major_exclusion` excludes strict major arcs.
- `triangle_competitor` supplies the fitting arc exceeding the base vertex length bound, `base_corner_angle` bounds the half-angle at a base vertex, and `triangle_max_properties` rules out full circles and both vertex endpoints in the triangle. `OMA.solution` assembles the checked proof of the type of `OMA.S_mo_460021.main`. [Lean proof](proof.lean)
