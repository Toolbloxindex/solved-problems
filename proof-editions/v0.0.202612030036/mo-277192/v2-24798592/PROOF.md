# More than $(k-1)(l-1)/2$ points in general position force a $(2,l)$-, $(3,3)$-, or $(k,2)$-polygon for $k,l\ge 3$

## Source and exact scope

In the MathOverflow problem “A new polygon forcing theorem,” yberman asks for a general proof of a polygon-forcing bound from a proposed generalization of the Erdős–Szekeres problem. The statement credited to @matteson in the OMA repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` records the conjectured bound for $k,l\ge 3$. [MathOverflow problem](https://mathoverflow.net/questions/277192)

The proof establishes that forcing bound for every pair of integer chain sizes $k,l$ at least three. For a finite planar set with distinct horizontal coordinates and no collinear triple, once the number of points exceeds half the product of one less than each chain size, the set contains an $l$-point cup closed by its endpoint segment, a quadrilateral whose upper and lower boundaries each consist of two edges, or a $k$-point cap closed by its endpoint segment.

Write a point $p$ as $(x_p,y_p)$. General position means that the $x$-coordinates are distinct and no three distinct points are collinear. A cap is a list of points in strictly increasing $x$-order with strictly decreasing successive edge slopes. A cup is a list in the same order with strictly increasing successive edge slopes. For $u,v\ge 2$, a $(u,v)$-polygon in $X$ is witnessed by a $u$-point cap and a $v$-point cup in $X$ with the same first and last points and with only those endpoints in common. Every point in the union is a vertex of its convex hull, meaning that it lies outside the convex hull of all the other points. Both chains count the two endpoints, so the polygon has $u+v-2$ vertices. A two-point list in increasing $x$-order qualifies as both a cap and a cup.

**Theorem.** Let $k,l\in\mathbb N$ with $k,l\ge 3$, and let $X\subseteq\mathbb R^2$ be finite with distinct $x$-coordinates and no three collinear points. If

$$
(k-1)(l-1)<2|X|,
$$

then $X$ contains a $(2,l)$-polygon, a $(3,3)$-polygon, or a $(k,2)$-polygon.

## Proof

### Turns and the $(3,3)$-polygon

For any three points $a,b,c$, define the turn by

$$
T(a,b,c)=(x_b-x_a)(y_c-y_a)-(y_b-y_a)(x_c-x_a).
$$

For points $p,q$ with $x_p<x_q$, write $m(p,q)=(y_q-y_p)/(x_q-x_p)$. When $x_a<x_b<x_c$, expansion gives

$$
T(a,b,c)=(x_b-x_a)(x_c-x_b)\bigl(m(b,c)-m(a,b)\bigr).
$$

Both factors preceding the slope difference are positive. Thus $T>0$ is a cup turn and $T<0$ a cap turn. The turn cannot be zero for three such points in $X$. Indeed, if it were zero, then $b=a+\frac{x_b-x_a}{x_c-x_a}(c-a)$, by the $x$-coordinate identity and the determinant equation for the $y$-coordinate. Lean checks the vector equality in both coordinate indices, $0$ for $x$ and $1$ for $y$, by clearing the nonzero denominator. This would put the three distinct points on one line.

We use the following convexity criterion. If a linear functional attains its unique maximum over a finite set at a point $p$, then $p$ is outside the convex hull of the other points. Those points lie in the open half-plane defined by the strict inequality that the functional is less than its value at $p$. This half-plane is convex, so it contains their convex hull. In particular, if every point has such a functional, the set is convex independent.

Suppose $a,b,c,d\in X$, with $x_b,x_c$ strictly between $x_a$ and $x_d$, and with $T(a,b,d)<0<T(a,c,d)$. The opposite signs make $b$ and $c$ distinct. The lists $(a,b,d)$ and $(a,c,d)$ are a cap and a cup, respectively, with just their endpoints in common. To check convex independence, set $m=m(a,d)$ and $H(q)=y_q-mx_q$. Then

$$
T(a,q,d)=(x_d-x_a)\bigl(H(a)-H(q)\bigr),
$$

so $H(c)<H(a)=H(d)<H(b)$. The functionals $-x$, $H$, $-H$, and $x$ attain their unique maxima on the four points at $a,b,c,d$, respectively. This verifies all requirements for a $(3,3)$-polygon.

Consequently, if $X$ has no $(3,3)$-polygon, for any two points $a,d\in X$ with $x_a<x_d$, all points of $X$ strictly between them in $x$ have the same turn sign with respect to the chord $ad$. Zero turns are excluded by general position, and opposite signs would give the four points just constructed. We call this the uniform sign property.

### Widths and the product bound

For $s\in\{+1,-1\}$, call a subset $Z\subseteq X$ a chain of sign $s$ if $sT(a,b,c)>0$ for every triple of its points in strictly increasing $x$-order. For $Y\subseteq X$, let $w_s(Y)$ be the largest size of a chain of sign $s$ in $Y$. The maximum exists because the family of subsets is finite and includes the empty chain. Subsets of a chain are chains of the same sign, and $w_s$ is monotone under inclusion. If $|Y|\le 2$, the whole set is a chain for either sign, so $w_s(Y)=|Y|$.

Assume $X$ has the uniform sign property. We prove by strong induction on subsets $Y\subseteq X$ that for $|Y|\ne 1$,

$$
2|Y|\le w_{+1}(Y)w_{-1}(Y).
$$

In the base case, Lean substitutes $n=|Y|$ for both widths and checks the natural-number cases $n=0,1,2$. The inequality $2n\le n^2$ holds with equality at $0$ and $2$. The case $n=1$ contradicts the induction statement’s hypothesis.

Let $|Y|>2$. Let $e,f$ be the leftmost and rightmost points in $Y$. There is a point strictly between them in $x$ by the cardinality assumption and distinctness of $x$-coordinates. Choose $s$ so that this point has positive signed turn relative to $ef$. Let $p\in Y$ maximize $D(q)=sT(e,q,f)$ over $q\in Y$. The maximum is positive and $D(e)=D(f)=0$, so $x_e<x_p<x_f$.

For $a,c\in Y$ with $x_a<x_p<x_c$, expanding the determinants gives

$$
(x_f-x_e)sT(a,p,c)
=
(x_c-x_p)\bigl(D(p)-D(a)\bigr)
+
(x_p-x_a)\bigl(D(p)-D(c)\bigr).
$$

Both terms on the right are nonnegative by maximality, and $x_f-x_e>0$. The turn on the left is nonzero by general position, and $s$ is nonzero in both sign cases. Hence $sT(a,p,c)>0$. For any $b\in Y$ with $x_a<x_b<x_c$, the uniform sign property applied to $ac$ now gives $sT(a,b,c)>0$. Thus every increasing triple whose extreme points lie strictly on opposite sides of $p$ has sign $s$.

Let $L=\{q\in Y:x_q\le x_p\}$ and $R=\{q\in Y:x_p\le x_q\}$. Write $L^-=L\setminus\{p\}$ and $R^-=R\setminus\{p\}$. Both closed sides are proper subsets since $e$ and $f$ lie strictly on opposite sides of $p$. Their intersection is $\{p\}$ by distinctness of $x$-coordinates.

If $U\subseteq L$ and $V\subseteq R$ are chains of sign $s$ that both contain $p$ or both omit it, then $U\cup V$ is also a chain of sign $s$. An increasing triple in the union with all $x$-coordinates at most $x_p$ lies in $U$, since the only point that could come from $V$ there is $p$ and its membership agrees. The corresponding triples at or to the right of $p$ lie in $V$. Every other triple has its extreme points strictly on opposite sides of $p$ and has the sign just proved. The size of the union is $|U|+|V|$ if both omit $p$, and $|U|+|V|-1$ if both contain it.

Take chains attaining the widths of $L$ and $R$. If exactly one contains $p$, delete it from that chain before taking the union, at a cost of one point. If both contain $p$, the union counts it once. In every case the resulting chain has at least $w_s(L)+w_s(R)-1$ points. Taking maximal chains in $L^-$ and $R^-$ gives a disjoint union and loses no point. Therefore

$$
w_s(L)+w_s(R)\le w_s(Y)+1,
\qquad
w_s(L^-)+w_s(R^-)\le w_s(Y).
$$

We obtain a disjoint partition $Y=U\sqcup V$ into proper subsets such that $w_s(U)+w_s(V)\le w_s(Y)$. If deleting $p$ lowers the width on the left, use $(U,V)=(L^-,R)$. The first inequality gives the desired bound since the width drops by at least one. If it lowers the width on the right, the same inequality gives the bound for $(L,R^-)$. If neither width drops, monotonicity gives $w_s(R)=w_s(R^-)$, and the second inequality gives the bound for $(L^-,R)$.

For either part $W$ of this partition, if $|W|\ne 1$, the induction hypothesis and monotonicity of $w_{-s}$ imply

$$
2|W|\le w_s(W)w_{-s}(W)\le w_s(W)w_{-s}(Y).
$$

If $|W|=1$, then $w_s(W)=1$, while any two points in $Y$ form a chain of sign $-s$, so $w_{-s}(Y)\ge 2$. The same bound $2|W|\le w_s(W)w_{-s}(Y)$ holds. Adding these bounds for $U$ and $V$ gives

$$
2|Y|\le \bigl(w_s(U)+w_s(V)\bigr)w_{-s}(Y)
\le w_s(Y)w_{-s}(Y)=w_{+1}(Y)w_{-1}(Y).
$$

This completes the induction.

### From widths to polygons

Let $Z\subseteq X$ be a chain of sign $s$ with at least two points. Order its points by $x$. This gives a list of length $|Z|$ with no repeats and strictly increasing $x$-coordinates. Applying the turn identity to consecutive triples shows that the successive slopes, multiplied by $s$, are strictly increasing. By transitivity this comparison holds for every earlier and later pair of slopes in the list. The list is a cup for $s=+1$ and a cap for $s=-1$.

To check convex independence, the left and right endpoints uniquely maximize $-x$ and $x$, respectively. For any interior point $p\in Z$, define

$$
\alpha=\max_{x_a<x_p,\ a\in Z} s\,m(a,p),
\qquad
\beta=\min_{x_p<x_b,\ b\in Z} s\,m(p,b).
$$

The extrema exist because $p$ has points on both sides and $Z$ is finite. Every signed slope on the left is less than every signed slope on the right, by the sign condition on triples $(a,p,b)$ and the turn identity. In particular $\alpha<\beta$. Put $h=(\alpha+\beta)/2$. For $q$ to the left of $p$, the inequality $s\,m(q,p)<h$ gives $s(y_p-y_q)<h(x_p-x_q)$ by multiplication by the positive denominator. For $q$ to the right, $h<s\,m(p,q)$ gives $h(x_q-x_p)<s(y_q-y_p)$. Both inequalities say that $hx-sy$ has strictly larger value at $p$ than at $q$. Thus each point uniquely maximizes a linear functional and the convexity criterion applies.

Use the ordered list of $Z$ for one boundary chain and its two endpoints in increasing $x$-order for the other. The chains share exactly their endpoints, all points belong to $X$, and the union is the convex independent set $Z$. This gives a $(2,|Z|)$-polygon for $s=+1$ or a $(|Z|,2)$-polygon for $s=-1$. If $2\le n\le w_s(X)$, choose an $n$-element subset of a chain attaining $w_s(X)$. It inherits the sign condition and gives a $(2,n)$- or $(n,2)$-polygon, according to the sign.

Now take $k,l,X$ under the theorem’s hypotheses. If a $(3,3)$-polygon exists, the conclusion holds. Otherwise we have the uniform sign property. If $w_{+1}(X)\ge l$ or $w_{-1}(X)\ge k$, the construction gives the $(2,l)$- or $(k,2)$-polygon, respectively. If both width tests fail, integrality gives $w_{+1}(X)\le l-1$ and $w_{-1}(X)\le k-1$. Since $(k-1)(l-1)\ge 4$ and $2|X|>(k-1)(l-1)$, we have $|X|\ge 3$, so the product bound applies. It gives

$$
2|X|\le w_{+1}(X)w_{-1}(X)\le (l-1)(k-1),
$$

contradicting the strict size hypothesis.

## Lean statements

- `OMA.S_mo_277192.main` is the universally quantified forcing statement. In the same namespace, `GeneralPosition`, `IsCap`, `IsCup`, and `HasPolygon` specify the point-set and polygon conditions. [Lean statement](statement.lean)
- In `OMA.Polygon277192`, `slope_turn`, `slope_turn_rev`, and `turn_ne` relate slope comparisons to the sign of the determinant and rule out zero turns. `balanced_polygon` constructs the $(3,3)$-polygon from opposite turns, and `uniform_of_no_balanced` derives the uniform sign property.
- `pivot` finds the point across which all spanning triples have one sign. `glue` and `glue_card` join chains and bound their combined size. `join_width` proves the two width inequalities, and `product_bound` proves the product estimate under the uniform sign property for sets whose cardinality differs from one.
- `convex_of_exposed` deduces convex independence from the linear functionals, and `chain_exposed` provides them for a chain. `sorted_points` and `slopes_pairwise` verify the order conditions. `chain_polygon` constructs the two boundary lists, and `width_forces` obtains the specified length by selecting a subset of a maximum chain.
- `OMA.solution` proves the forcing statement specified by `OMA.S_mo_277192.main`. [Lean proof](proof.lean)
