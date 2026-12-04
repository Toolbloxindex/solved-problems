# A convex polyhedral solid with a cut into two congruent nonconvex pieces and no cut into two congruent convex pieces

## Source and exact scope

Nandakumar R asks whether a three-dimensional convex polyhedral solid can be cut into two congruent nonconvex polyhedral solids while admitting no cut into two congruent convex solids. [MathOverflow problem 472185](https://mathoverflow.net/questions/472185)

The upstream Lean repository records the statement at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @journeyseeker29-dotcom). The example is a three-dimensional pyramid whose two nonconvex polyhedral pieces match by a quarter-turn. Every division of that pyramid into two convex solids fails to give matching pieces, even with reflections allowed. The exhibited pieces are path connected and have disconnected interiors. This answers the main existence question for two pieces in three dimensions. The source also discusses higher dimensions, more pieces, and a characterization of the solids with the stated property.

A convex polyhedral solid is the convex hull of a finite set with nonempty interior. A polyhedral solid is a union of a nonempty finite family of convex polyhedral solids. A cut into $A,B$ means $P=A\cup B$ with disjoint interiors, allowing shared boundary points. Congruence means that a bijective isometry of the ambient space takes one piece onto the other, with reflections allowed. A convex solid is any convex set with nonempty interior, with no closedness requirement.

**Theorem.** There exist a convex polyhedral solid $P\subseteq\mathbb R^3$, polyhedral solids $A,B\subseteq\mathbb R^3$, and a bijective isometry $e$ of $\mathbb R^3$ such that $P=A\cup B$, $\operatorname{int}(A)\cap\operatorname{int}(B)=\varnothing$, and $e(A)=B$. For the same $P$, no convex solids $C,D\subseteq\mathbb R^3$ and bijective isometry $g$ of $\mathbb R^3$ satisfy $P=C\cup D$, $\operatorname{int}(C)\cap\operatorname{int}(D)=\varnothing$, and $g(C)=D$.

## Proof

### A pyramid and its quarter-turn cut

For $p=(x,y,z)$ write $t=z/10$, $u=2x-y$, and $v=x+2y$. Let $P$ be the intersection of the following six closed half-spaces, in the displayed order.

$$
t\le 1,\qquad -x\le 2t,\qquad x\le 2t,\qquad -y\le 2t,\qquad
3y-x\le 5t,\qquad 3x+y\le 5t.
\tag{1}
$$

The set is convex because linear inequalities are preserved by convex combinations. Its points satisfy $0\le t\le1$ and $|x|,|y|\le 2t$. Indeed the two bounds on $x$ give $t\ge0$, and adding $3y-x\le5t$ to one third of $3x+y\le5t$ gives $y\le2t$. The origin $O$ is therefore the only point at height zero. The five side inequalities are homogeneous, so every point with $t>0$ scales along its ray from $O$ to the base at $t=1$.

Let $A$ be the part of $P$ on which $u,v$ are both nonnegative or both nonpositive. Write $M=(0,0,10)$ and name the base points
$E=(2,-1,10)$, $N=(1,2,10)$, $W=(-2,1,10)$, $S=(-1,-2,10)$, and $K=(-2,-2,10)$.
Then $A$ is the union of three tetrahedra. In the table, the weights in each row are those of $M$ and the two listed base points, in that order. The remaining weight, $1-t$, is assigned to $O$.

| Region in $P$ | Other base points | Weights | Point satisfying all region inequalities strictly |
|---|---|---|---|
| $u,v\ge0$ | $E,N$ | $t-(u+v)/5,\ u/5,\ v/5$ | $(3/4,1/4,15/2)$ |
| $u,v\le0$, $x\le y$ | $W,K$ | $t+x/2,\ (y-x)/3,\ -v/6$ | $(-1,-1/4,15/2)$ |
| $u,v\le0$, $y\le x$ | $S,K$ | $t+y/2,\ x-y,\ -u/2$ | $(-3/4,-1,15/2)$ |

The first weight in each row is nonnegative by, respectively, $3x+y\le5t$, $-x\le2t$, and $-y\le2t$. The other weights are nonnegative by the region conditions, and the three weights sum to $t$. Substituting the vertices in the resulting convex combination gives $(x,y,10t)$. Conversely, each region is convex. For each of the three rows of the table, Lean verifies that $O$, $M$, and the two listed base points satisfy all six inequalities in (1) and the additional inequalities for that region. The region therefore contains the convex hull of those four vertices. Lean also verifies that the test point in each row satisfies the same inequalities strictly. Strict satisfaction of finitely many continuous linear inequalities gives an open neighborhood in the region. All three convex hulls thus have nonempty interior.

Let $R(x,y,z)=(-y,x,z)$ and $B=R(A)$. The map $R$ preserves squared Euclidean distances and has inverse $(x,y,z)\mapsto(y,-x,z)$. It maps each of the three convex hulls to the convex hull of its image vertices, by linearity, and preserves their nonempty interiors, since it is a homeomorphism. Thus $B$ is a polyhedral solid congruent to $A$.

We verify that $B$ consists exactly of the points of $P$ on which $u\le0\le v$ or $v\le0\le u$. The inverse quarter-turn sends $(u,v)$ to $(v,-u)$, so it suffices to show that on these mixed-sign regions $p\in P$ if and only if $R^{-1}p\in P$. The two versions of (1) have in common the height bound and $3y-x\le5t$. Using the consequences $|x|,|y|\le2t$ of either version, the only checks needed are $-3x-y\le5t$ when passing from $p\in P$ to $R^{-1}p\in P$, and $3x+y\le5t$ in the reverse direction. For the first check, if $v\ge0$, then $-3x-y\le-5x/2\le5t$. If $u\ge0$, then $-2t\le y\le2x$, so $x\ge-t$ and $-3x-y\le5t$. For the reverse check, if $u\le0$, then $2x\le y\le2t$, so $3x+y\le5t$. If $v\le0$, then $3x+y\le5x/2\le5t$. These cases cover both mixed-sign regions.

The four sign regions cover $P$. The intersection $A\cap B$ lies in $\{u=0\}\cup\{v=0\}$ and has empty interior. Indeed, moving a point by $s(1,0,0)$ changes $u,v$ by $2s,s$, respectively, so at most two values of $s$ can keep the point in that union of planes. Hence the interiors of the two pieces are disjoint. The three tetrahedra of $A$ share the segment from $O$ to $M$, so $A$ is path connected. Its interior lies in the two open regions $u,v>0$ and $u,v<0$. A point of $A$ with $u=0$ or $v=0$ has arbitrarily close points where $u,v$ have opposite strict signs, since $u,v$ are independent horizontal coordinates. Both open regions contain interior points of $A$, by the strict witnesses in the table, so its interior is disconnected. The same properties hold for $B$ by congruence.

Finally, $P=A\cup B$ is convex and contains all the vertices of these six tetrahedra. Thus it equals the convex hull of their combined finite vertex set and has nonempty interior. In particular it is compact, by compactness of the convex hull of a finite set in Euclidean space.

### Reducing any convex cut to two closed halves

Suppose there were a cut into convex sets $C,D$ with nonempty interiors, and an isometry $g$ taking $C$ onto $D$. Their interiors are disjoint nonempty open convex sets. The open-set geometric Hahn–Banach separation theorem gives a continuous linear functional $f$ and a real $c$ with $f<c$ on $\operatorname{int}(C)$ and $f>c$ on $\operatorname{int}(D)$.

The closure of each interior equals the closure of its piece. In a convex set, the open segment from an interior point to any point of the set stays in the interior, since a ball about the interior endpoint scales to a ball about each point of the open segment. This makes every point of the piece a limit of interior points. Continuity now gives $f\le c$ on $\overline C$ and $f\ge c$ on $\overline D$. The closures cover $P$, since closure commutes with finite unions and $P$ is closed. For any $q\in P$ with $f(q)\le c$, take $a\in\operatorname{int}(C)$. The open segment from $a$ to $q$ is in $P$ with $f<c$, so it lies in $\overline C$. Taking its limit at $q$ gives $q\in\overline C$. The same argument starting in $\operatorname{int}(D)$ gives
$$
\overline C=P\cap\{f\le c\},\qquad \overline D=P\cap\{f\ge c\}.
$$
Call these halves $Q_-$ and $Q_+$. They are congruent because $g$ is a homeomorphism. Each half has a point satisfying all its seven inequalities strictly. Take a point from each of the original piece interiors. Strict separation handles the cutting inequality, and each point is interior to $P$ because the pieces are subsets of $P$. For (1), every point of $\operatorname{int}(P)$ satisfies all six inequalities strictly. The point $J=(0,0,5)$ satisfies them strictly, a machine-checked substitution into the six rows. If an interior point were on an equality plane in (1), moving a small distance directly away from $J$ would violate that inequality while staying in $P$.

We will use that any bijective Euclidean isometry is affine. To see the argument used here, translate its image of the origin to zero. The resulting surjection preserves dot products by the identity $2p\cdot q=\|p\|^2+\|q\|^2-\|p-q\|^2$. Pairing with all image vectors detects equality of vectors, so additivity and real homogeneity follow by pairing the two sides of each identity. In particular an isometry fixing the origin is linear.

### The cutting plane must contain the apex

For an intersection $Q$ of finitely many closed half-spaces, call the equality set of a supporting linear inequality a proper exposed face if the inequality is strict somewhere in $Q$. We use facets in the sense of maximal proper exposed faces under inclusion. In the half-space descriptions here, every nonempty proper exposed face lies in the equality set of some defining inequality. Otherwise, for each defining inequality choose a point of the face where that inequality is strict. Starting at any point of the face, take the midpoint with each of these witnesses in turn. Each midpoint stays in the face and retains all strict inequalities already obtained, while making the witness's inequality strict. The final point is therefore interior to $Q$. Moving it a small distance away from a point where the supporting inequality is strict would violate that inequality.

Since $Q_-$ and $Q_+$ each have a point strict in all rows, every defining equality set is itself a proper exposed face. The preceding argument then implies that every nonempty facet equals a defining equality set. Conversely, if a point is tight in just one defining inequality, its equality set is a facet. Any larger proper exposed face would have to be contained in a defining equality set through the same point, which forces the same row. Affine isometries and their inverses transport supporting inequalities, preserving proper exposed faces and inclusion, so they carry facets to facets.

Suppose $c>0$. The apex $O$ belongs to $Q_-$ and lies in five distinct facets there, one from each side inequality. For the five side rows of (1) in order, use the points
$$
(-1,0,5),\quad (1,-3/4,5),\quad (0,-1,5),\quad
(0,5/6,5),\quad (5/6,0,5).
$$
Lean machine-checked, for each of the five points and each of the six rows in (1), equality in the corresponding side row and strict inequality in the other five rows. Scaling each point toward $O$ by a sufficiently small positive factor preserves that pattern and also gives $f<c$, since $f(O)=0<c$. Thus each scaled point certifies a distinct facet, and all five contain $O$.

At any point of $P$ other than $O$, at most two side rows can be tight. Here $t>0$, so $x=-2t$ and $x=2t$ cannot both hold. If $y=-2t$, then $3y-x\le-4t$ and $3x+y\le4t$, leaving at most one tight side row besides the bottom row $-y=2t$. If $y\ne-2t$ and $x=-2t$, then $3x+y\le-4t$, leaving only $3y-x=5t$ as a possible second equality. If $y\ne-2t$ and $x=2t$, then $3y-x\le4t$, leaving only $3x+y=5t$. If none of these coordinate equalities holds, only the two sloping rows can be tight. Including the base and cut rows gives at most four tight rows in either half at a non-apex point. In the checked finite count, with cut and base numbered $0,1$ and side rows $2$ through $6$, the six possibilities (left with or without bottom, right with or without bottom, then neither with or without bottom) are contained respectively in
$$
\{0,1,2,4\},\quad\{0,1,2,5\},\quad
\{0,1,3,4\},\quad\{0,1,3,6\},\quad
\{0,1,4\},\quad\{0,1,5,6\}.
$$
For each of these six subsets of the seven row indices, Lean checks that the set contains the cut and base indices and all side indices left possible by that case, and that it has at most four elements. Since $O\notin Q_+$ when $c>0$, its image would have to lie in five distinct facets at a point with at most four tight rows, which is impossible. If $c<0$, exchange the halves using $-f,-c$ and $g^{-1}$ to obtain the same contradiction. Thus $c=0$.

### A congruence of the halves fixes the apex and preserves height

For $c=0$, both halves are closed under nonnegative scaling as long as the resulting height is at most $10$. In either half call a point midpoint-extreme if it is the midpoint of two points of that half only when the two points coincide. An affine bijection preserves this property. The apex is midpoint-extreme because every other point has positive height. Every midpoint-extreme point other than the apex lies in the base plane $t=1$. Indeed, if $0<t(p)<1$, the two distinct points $(1-\delta)p$ and $(1+\delta)p$ belong to the same half for sufficiently small $\delta>0$ and have midpoint $p$.

The base section of $Q_-$ is a closed subset of the compact set $P$, and contains at least two points. To see the latter, take an interior point of $Q_-$ where all seven inequalities are strict and move it slightly in the $x$ direction. This gives two distinct points of the same positive height in $Q_-$. Scaling both to $t=1$ gives two distinct base points.

This base section contains two distinct points that are midpoint-extreme in $Q_-$. First maximize squared distance from $O$ over the base section to obtain $p$, then maximize squared distance from $p$ over the same section to obtain $q$. The maxima exist by compactness, and $q\ne p$ because some base point differs from $p$. A maximizer of squared distance from any fixed point $w$ is midpoint-extreme in the set over which it is taken, by
$$
\left\|\frac{a+b}{2}-w\right\|^2
=\frac{\|a-w\|^2+\|b-w\|^2}{2}-\frac{\|a-b\|^2}{4}.
$$
Any midpoint representation of a base point by two points of $Q_-$ has both endpoints in the base because their heights are at most $10$. Thus $p,q$ are midpoint-extreme in the whole half.

If $g(O)$ were a base point of $Q_+$, both $g(p)$ and $g(q)$ would have to be the apex. Indeed, any two base points of $P$ have squared distance at most $4^2+4^2=32$ because their horizontal coordinates lie in $[-2,2]$, whereas the squared distance from $O$ to any base point is at least $100$. Since $g$ preserves distance, neither $g(p)$ nor $g(q)$ could lie in the base with $g(O)$. Each is midpoint-extreme, so each would have to be $O$, contradicting injectivity. This forces $g(O)=O$ and makes $g$ linear.

If $p$ is a base point of $Q_-$, write $s=t(g(p))$. This is positive because $p\ne O$ and $g$ fixes $O$. Scaling $g(p)$ by $1/s$ gives a point in the base of $Q_+$. Its preimage is $p/s$ by linearity, so its preimage's normalized height $1/s$ is at most $1$. As $s\le 1$, it follows that $s=1$. Scaling any nonzero point of $Q_-$ to the base now shows that $g$ preserves height on $Q_-$. The linear functional $z\circ g-z$ thus vanishes on an open set and is zero everywhere. Explicitly, for an interior point $a$ of $Q_-$ and arbitrary vector $d$, compare its values at $a$ and $a+\epsilon d$ for sufficiently small $\epsilon>0$. Finally, $g$ fixes the vertical axis pointwise. At each point of the axis the distance to $O$ is the absolute value of the height, and preserving both quantities forces the horizontal coordinates to stay zero.

### Eliminating the remaining isometries

Exchange $Q_-,Q_+$, replace $f$ by $-f$, and use $g^{-1}$ if necessary so that $K=(-2,-2,10)$ belongs to $Q_-$. All conclusions above apply to this orientation of the congruence. The fixed point $J=(0,0,5)$ belongs to $P$. If $f(J)\le0$, its image is in $Q_+$ and $f(J)\ge0$. If $f(J)\ge0$, its preimage is in $Q_-$ and $f(J)\le0$. Hence $f(J)=0$, and $f(M)=0$ since $M=2J$.

The isometry reverses the weak signs of $f$ on all vectors. If $f(d)\le0$, then for sufficiently small $\epsilon>0$ the point $J+\epsilon d$ is in $P$ since $J$ is interior. It belongs to $Q_-$ by $f(J)=0$, so $g(J+\epsilon d)=J+\epsilon g(d)$ belongs to $Q_+$. This gives $f(g(d))\ge0$. Applying the same argument to $-d$ shows that $f(d)\ge0$ implies $f(g(d))\le0$.

Let $L_0=(2,-2,10)$. The only base points of $P$ at squared distance $108$ from $O$ are $K$ and $L_0$. The distance equation at height $10$ is $x^2+y^2=8$, and the coordinate bounds give $|x|,|y|\le2$, so both absolute values are $2$. Of the four possible pairs, $(2,2)$ violates $3x+y\le5$ and $(-2,2)$ violates $3y-x\le5$. The two pairs with $y=-2$ satisfy all six inequalities in (1). In particular $g(K)$ is $K$ or $L_0$, because $K\in Q_-$ and $g$ preserves its height and distance to $O$.

Write $H_1=L_0-M=(2,-2,0)$ and $H_2=K-M=(-2,-2,0)$. These form an orthogonal basis of the horizontal plane with squared lengths $8$. The map $g$ fixes $M$, so $g(H_2)$ equals $H_2$ or $H_1$. Since $g$ is a linear isometry that preserves height, $g(H_1)$ is horizontal, perpendicular to $g(H_2)$ and has the same length as $H_1$. Thus if $g(H_2)=H_2$, then $g(H_1)=\pm H_1$, and if $g(H_2)=H_1$, then $g(H_1)=\pm H_2$. In the first two cases and in the case $g(H_2)=H_1$, $g(H_1)=H_2$, applying $g$ twice fixes the basis $H_1,H_2,M$. In the remaining case $g(H_2)=H_1$, $g(H_1)=-H_2$, the square of $g$ negates the horizontal plane and fixes the vertical axis. This would give $f(g^2(a))=-f(a)>0$ at the strict point $a$ of $Q_-$ because $f(M)=0$. But applying the sign reversal twice to $f(a)<0$ gives $f(g^2(a))\le0$. Consequently $g^2$ is the identity.

Now $g$ maps $Q_+$ back onto $Q_-$, so it preserves their union $P$. It permutes $K,L_0$ because both are base points of $P$ at squared distance $108$ from $O$. If it fixes both, it fixes $H_1,H_2,M$ and thus every vector, which violates sign reversal at $a$. If it swaps them, it interchanges $H_1,H_2$ and fixes $M$, so it acts by $(x,y,z)\mapsto(-x,y,z)$. In that case $N=(1,2,10)$ would be sent to $(-1,2,10)$. Lean verifies that $K,L_0,N$ satisfy all six inequalities in (1), that $K,L_0$ have squared distance $108$ from $O$, and that the reflected $N$ violates $3y-x\le5t$ since $7>5$. This contradicts preservation of $P$. The assumed convex cut therefore cannot exist.

Both $A$ and $B$ have nonempty interior. If either were convex, their congruence would make both convex, giving exactly the cut just ruled out. Thus both pieces are nonconvex.

## Lean statements

- `OMA.S_mo_472185.main` states the existence of the convex polyhedral solid and its congruent polyhedral cut, together with the exclusion of every congruent cut into two convex solids with nonempty interior. The definitions `OMA.S_mo_472185.IsConvexPolytope`, `OMA.S_mo_472185.IsPolyhedralSolid`, `OMA.S_mo_472185.IsCut`, and `OMA.S_mo_472185.Congruent` give the conventions for these terms. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement. The private lemmas `pyramid_example` and `pyramid_no_convex_cut` establish the construction and obstruction, respectively. Within the obstruction, `convex_cut_closures` reduces a convex cut to closed halves, `apex_forced` places the cut through the apex, and `impossible_from_corner` rules out a congruence of those halves. [Lean proof](proof.lean)
