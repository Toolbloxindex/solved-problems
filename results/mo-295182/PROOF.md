# A counterexample to equality of the first Baire and first homotopic Baire classes in the plane

## Source and exact scope

The MathOverflow problem asks whether there are path-connected subspaces $X,Y\subseteq\mathbb R^2$ for which the first Baire class strictly contains the first homotopic Baire class. MasleniZZa is credited for the problem. [MathOverflow problem](https://mathoverflow.net/questions/295182)

Statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

A sequence of continuous maps $X\to Y$ is equivalent to a continuous map $X\times\omega\to Y$, since $\omega$ is discrete. The integer-time slices of a jointly continuous map $X\times[0,\infty)\to Y$ are continuous maps $X\to Y$, so the first homotopic Baire class is contained in the first Baire class.

For the constructed pair of path-connected planar subspaces, a sequence of continuous maps converges at every point. Every jointly continuous family indexed by nonnegative real time fails to recover that same limit at integer times somewhere in the domain. This answers the problem affirmatively.

**Counterexample.** There exist path-connected subspaces $X,Y\subseteq\mathbb R^2$, with their subspace topologies, and a map $f\colon X\to Y$ such that a sequence of continuous maps $F_n\colon X\to Y$ satisfies $F_n(x)\to f(x)$ for every $x\in X$ as $n\to\infty$ through $\mathbb N$. There is no jointly continuous map $H\colon X\times[0,\infty)\to Y$ for which $H(x,n)\to f(x)$ for every $x\in X$ as $n\to\infty$ through $\mathbb N$.

## Proof

### An oscillating set with connected fibers

Enumerate the rationals without repetition as $(q_i)_{i\ge 0}$, using the enumeration of $\mathbb Q$ in the checked construction. Set $a_i=2^{-i}/16$. For $v\in[-1,1]$ put
$$
E_v(u)=\tfrac12+\sum_{i\ge 0} a_i
\begin{cases}
v,& u=q_i,\\
\sin(1/(q_i-u)),&u\ne q_i.
\end{cases}
$$
Write $\ell=E_{-1}$ and $h=E_1$. Each summand is bounded in absolute value by $a_i$, and $\sum_i a_i=1/8$. The geometric tail bounds the error of each partial sum uniformly in $u$, and both edges lie in $[3/8,5/8]$. Termwise comparison gives $\ell\le h$. At irrational $u$ the edges agree and both are continuous there. In fact each summand is continuous away from its own $q_i$, and the uniform tail bound lets us prove continuity at any point where all retained summands are continuous. For a prescribed error, take a partial sum with tail less than a third of that error, then use continuity of the partial sum and bound the tails at both points.

Let $R_{v,j}$ be $E_v$ with the $j$th summand omitted, retaining the constant $1/2$. This function is continuous at $q_j$, and its value there is independent of $v$ because the rationals occur without repetition. Write that common value as $R_j$. Thus
$$
\ell(q_j)=R_j-a_j,qquad h(q_j)=R_j+a_j.
$$
The inequality $\ell(u)\ge R_{-1,j}(u)-a_j$, with equality at $q_j$, gives lower semicontinuity of $\ell$ there. Indeed any strict lower bound at $q_j$ holds in a neighborhood by continuity of the displayed lower bound. Likewise $h(u)\le R_{1,j}(u)+a_j$ gives upper semicontinuity of $h$. At irrationals both properties follow from continuity.

For $b\ge a$ let
$$
K_{a,b}=\{(u,y): a\le u\le b,\ \ell(u)\le y\le h(u)\},\qquad K=K_{3,4}.
$$
The epigraph of a lower semicontinuous function and the hypograph of an upper semicontinuous function are closed. Their intersection over $[a,b]$ lies in the compact rectangle $[a,b]\times[3/8,5/8]$, so $K_{a,b}$ is compact. It is also connected. In a separation into two nonempty relatively closed parts, the entire vertical interval over each $u\in[a,b]$ would belong to one part, by connectedness of intervals. The projections of the two parts would then be disjoint, nonempty compact sets covering $[a,b]$. Compact subsets of the real line are closed, so this would separate the interval.

We need a local consequence of the oscillation. For any $w\in[-1,1]$, the value $R_j+a_jw$ can be approximated by $E_v(u)$ arbitrarily close to $q_j$ on either chosen side, with $u$ drawn from any fixed dense subset of $\mathbb R$. To see this, let $\sigma=1$ for the left side and $\sigma=-1$ for the right side. By the intermediate value theorem on $[-\pi/2,\pi/2]$, choose $\theta$ with $\sin\theta=\sigma w$. The positive numbers $T=\theta+2\pi n$ can be made arbitrarily large, and at $u=q_j-\sigma/T$ the sine in the $j$th summand is $w$, by periodicity and oddness. More explicitly, for a given height error $\varepsilon>0$, first restrict the distance to $q_j$ so that $|R_{v,j}(u)-R_j|<\varepsilon/2$. Within this distance and any prescribed one-sided interval, continuity of the sine expression away from $q_j$ gives an open interval where its value differs from $w$ by less than $\varepsilon/(2a_j)$. The dense subset meets this interval, and adding the two errors gives the desired bound.

Every point of $K$ with rational first coordinate $q_j$ has height $R_j+a_jw$ for some $w\in[-1,1]$. Applying the approximation with $v=-1$ and the dense set of irrationals shows that points of $K$ with irrational first coordinate are dense in $K$. At $q_j=3$ take the right side, and at $q_j>3$ take the left side within $[3,4]$. In particular, every nonempty relatively open $U\subseteq K$ contains a connected subset with two distinct first coordinates. Choose $(u_0,y_0)\in U$ with $u_0$ irrational, so $3<u_0<4$ and both edges have value $y_0$ there. Take a relative open ball in the maximum metric centered at this point and contained in $U$. Continuity of both edges at $u_0$ gives a sufficiently small $d>0$ such that $[u_0-d,u_0+d]\subseteq[3,4]$ and the whole strip $K_{u_0-d,u_0+d}$ lies in the ball. Indeed, both its horizontal distances and the distances of both edges from $y_0$ can be made smaller than the radius, which bounds all intervening heights as well. This strip is connected and has nonempty fibers at both endpoints.

### The target and its path invariant

Take $Y$ to be the union of the horizontal segments $[0,4]\times\{0\}$ and $[0,4]\times\{1\}$, the vertical segment $\{0\}\times[0,1]$, and one more vertical segment over each $u\in[3,4]$, given by
$$
\{u\}\times
\begin{cases}
[\ell(u),1],&u\in\mathbb Q,\\
[0,h(u)],&u\notin\mathbb Q.
\end{cases}
$$
The first three segments form a path-connected set. Each additional segment meets one of the horizontal segments, at height $1$ for rational $u$ and at height $0$ for irrational $u$. Concatenating paths along these segments proves path connectedness. All heights lie in $[0,1]$ and $K\subseteq Y$ by the edge bounds.

Give each point of $Y$ a label in $\{0,1\}$. At heights $0$ and $1$, use the height as the label. At all intermediate heights, use $1$ for rational first coordinate and $0$ for irrational first coordinate. In the strip $1<u<2$, there are only the two horizontal segments, so the label is locally constant there in $Y$. Also, wherever $u>1$, a point of height below $3/8$ has label $0$, and one above $5/8$ has label $1$. For intermediate heights this follows from the bounds on the rational segments' lower ends and the irrational segments' upper ends. Such a point lies on one of those vertical segments, since it is off the three initial segments.

We show that the label is constant along any continuous path segment in $Y$ that stays in $u>1$. First suppose the path stays at heights in $(0,1)$ as well. Write its coordinates as $u(r),y(r)$ on a time interval $[s,t]$. If $u(s)<u(t)$, choose a rational $q_j$ strictly between them. The times with $u(r)=q_j$ form a nonempty closed subset of $[s,t]$, by continuity and the intermediate value theorem. Its least element $c$ satisfies $s<c$ and $u(r)<q_j$ for $s\le r<c$, again by the intermediate value theorem. Set
$$
\varepsilon=(h(q_j)-\ell(q_j))/5=2a_j/5>0.
$$
Choose $d\in(s,c)$ sufficiently close to $c$ that $|y(r)-y(c)|<\varepsilon$ for $d\le r\le c$. Every abscissa in $(u(d),q_j)$ occurs on this last interval. The one-sided approximation proved above, using $v=1$, $w=-1$, and the dense set of irrationals, gives an irrational $x$ in this interval with $|h(x)-\ell(q_j)|<\varepsilon$. Using $v=-1$, $w=1$, and the dense set of rationals gives a rational $z$ in the same interval with $|\ell(z)-h(q_j)|<\varepsilon$. At the corresponding times, the path's heights are at most $h(x)$ and at least $\ell(z)$, respectively. Their difference is therefore greater than $h(q_j)-\ell(q_j)-2\varepsilon=3\varepsilon$, whereas both lie within $\varepsilon$ of $y(c)$. This contradiction rules out an increase. The reversed path, obtained by substituting $s+t-r$ for $r$ on $[s,t]$, rules out a decrease by the same argument. Thus the first coordinate is constant on any interval where the path stays at intermediate heights and to the right of $u=1$.

On a path segment in $u>1$, the label is consequently locally constant in time. Near a time with height $0$ or $1$, continuity keeps the height below $3/8$ or above $5/8$, respectively. Near an intermediate height, continuity gives a relative time interval wholly in $(0,1)$ in height. Any two times in it have equal first coordinates by the preceding argument and hence equal labels. A locally constant map on a connected interval is constant, since its distinct values would give disjoint open parts. This proves the claimed path invariant.

### The domain and the approximating sequence

Set $s_i=8^{-i}$ and $C_i(u,y)=(s_i u,s_i(y+1))$. Define
$$
X=(\{0\}\times[0,2])\ \cup\ \bigcup_{i\ge 0} C_i(Y).
$$
Each copy is path connected as a continuous image of $Y$ and meets the vertical segment at $C_i(0,0)=(0,s_i)$. Thus every point can be joined to the origin by paths in $X$.

To define continuous maps that recover finitely many copies at a time, put
$$
 B(t)=\max(0,\min(1,2t-1,3-t)),\qquad
 S(t)=\max(0,\min(t-1,3-t)),
$$
and set
$$
 D_i(u,y)=\big((u/s_i)B(y/s_i),\ S(y/s_i)\big),\qquad
 F_n(u,y)=\sum_{i<n}D_i(u,y).
$$
These are continuous plane maps by continuity of the arithmetic operations and finite minima and maxima. For $1\le t\le2$, $B(t)=1$ and $S(t)=t-1$, so $D_i(C_i(p))=p$ for $p\in Y$. For $t\le1/2$ or $t\ge3$ both functions vanish. In particular $D_i$ vanishes outside the height interval $(s_i/2,3s_i)$. These intervals are disjoint, since for $i<j$ one has $3s_j\le 3s_i/8<s_i/2$. The heights of $C_j(Y)$ lie in $[s_j,2s_j]\subset(s_j/2,3s_j)$, so only $D_j$ can contribute there. The sum is therefore the inverse of $C_j$ on $C_j(Y)$ for $j<n$, and is zero there for $j\ge n$. On the vertical segment at most one summand is nonzero, and its first coordinate vanishes. The bound $0\le S(t)\le1$ holds because $t-1\le1$ for $t\le2$ and $3-t\le1$ for $t\ge2$. Hence on the vertical segment the sum lies in $\{0\}\times[0,1]$. This verifies that every $F_n$ restricts to a continuous map $X\to Y$.

Define $f(p)$ as the eventual value of $F_n(p)$. On a copy the value stabilizes as soon as its index is included. On the vertical segment at positive height, $s_i\to0$ implies $3s_i$ is eventually less than that height, and at the origin all summands vanish. Thus $f$ is defined everywhere, with $f(C_i(k))=k$ for $k\in K$ and $f(0,0)=(0,0)$. Pointwise eventual equality gives the required convergence.

### Why there is no continuous interpolation

Suppose a jointly continuous $H$ had $H(p,n)\to f(p)$ at every $p\in X$. Write $\pi(u,y)=u$. Convergence at the origin gives an integer $m$ with $\pi H((0,0),m)<1$. By continuity at this fixed time, the inequality holds in a relative neighborhood of the origin in $X$. Since $K\subseteq[3,4]\times[3/8,5/8]$, every point of $C_i(K)$ has distance at most $4s_i$ from the origin in the maximum metric. As $s_i\to0$, a whole copy $C_i(K)$ lies in the neighborhood for some $i$.

Consider the closed subset
$$
 V=Y\cap([5/2,\infty)\times[1/4,3/4]).
$$
Each $k\in K$ satisfies the coordinate bounds strictly, so it lies in the relative interior of $V$ in $Y$. For each integer $N$, the set of $k\in K$ for which $H(C_i(k),n)\in V$ at every integer $n\ge N$ is closed in $K$, as an intersection of closed preimages under continuous slices. These sets cover $K$ by convergence to $k$. The space $K$ is nonempty, since it contains $(3,\ell(3))$, and is compact metrizable, hence a Baire space by the Baire category theorem. Some such closed set therefore contains a nonempty relatively open set $U\subseteq K$. Choose a connected subset $L\subseteq U$ with points $k_1,k_2$ satisfying $\pi k_1<\pi k_2$, as proved above. Pointwise convergence at these two points preserves this strict order for sufficiently large integer times. Choose an integer $j\ge m,N$ large enough that
$$
\pi H(C_i(k_1),j)<\pi H(C_i(k_2),j).
$$
Write $G(k,t)=H(C_i(k),t)$ for $k\in L$. This map is jointly continuous. At time $m$ all first coordinates are below $1$, and at time $j$ they are at least $5/2$.

For a fixed $k\in L$, let $c$ be the last time in $[m,j]$ at which $\pi G(k,c)\le3/2$. This time exists because the defining set is closed in the compact interval and contains $m$. It is less than $j$, and continuity gives $\pi G(k,c)=3/2$, since a strict inequality would hold at some later time as well. On $[c,j]$ the path stays in $u>1$. For all $k'$ in some neighborhood of $k$ in $L$, the path $G(k',t)$ also stays in $u>1$ throughout $[c,j]$. Indeed the open preimage of $u>1$ contains $\{k\}\times[c,j]$. Cover this fiber by open product neighborhoods in the preimage, take a finite subcover in time, and intersect their neighborhoods of $k$. At time $c$ the label of $G(k',c)$ also agrees with that of $G(k,c)$ after shrinking the neighborhood, by local constancy in $1<u<2$. The path invariant now gives the same label at time $j$ for $k'$ and $k$. Since $L$ is connected, this locally constant label is constant on $L$.

The continuous real map $k\mapsto\pi G(k,j)$ on $L$ has two distinct values by the choice of $j$, so its image contains the interval between them. This interval contains both a rational and an irrational number. All of $G(L,j)$ lies in $V$, so its heights are strictly between $0$ and $1$. The points realizing the rational and irrational coordinates therefore have labels $1$ and $0$, contradicting constancy. This rules out $H$.

The Lean proof transports the construction from the product plane to two-dimensional Euclidean space by a coordinate homeomorphism. Write $e_X$ and $e_Y$ for its restrictions to $X$ and $Y$, with codomains the respective images. The images are path connected, and $e_Y\circ F_n\circ e_X^{-1}$ converges pointwise to $e_Y\circ f\circ e_X^{-1}$ by continuity of $e_Y$. If an interpolation $H'$ existed on the images, then $(x,t)\mapsto e_Y^{-1}(H'(e_X(x),t))$ would give an interpolation on $X$ and $Y$ with integer-time limit $f$, by continuity of $e_Y^{-1}$.

## Lean statements

- `OMA.S_mo_295182.main` states the existence of the two path-connected planar subspaces and a map with pointwise continuous approximations and no jointly continuous interpolation converging at the integers. [Lean statement](statement.lean)
- The private declarations in `OMA.Mo295182` supply the construction. `core_compact` and `core_connected` establish compactness and preconnectedness of the completed strips, and `core_small` finds a preconnected set with distinct first coordinates in each nonempty relatively open subset of the strip over $[3,4]$. `target_pathConnected` gives path connectedness of the target, while `pathFlat` and `tag_path` give the coordinate and label restrictions along paths.
- `uniformBand` supplies the common late-time band on a relatively open set, and `finalLabel` proves constancy of the final label under the crossing hypotheses. `plane_example` uses these facts with the shrinking-copy construction, and `counterexample` applies it to the explicit target. `domain_connected` supplies path connectedness of the domain.
- `OMA.solution` proves the type of `OMA.S_mo_295182.main` by transporting the product-plane construction to Lean's Euclidean plane. [Lean proof](proof.lean)
