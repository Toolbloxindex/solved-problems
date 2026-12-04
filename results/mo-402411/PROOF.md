# A counterexample to greedy packing of three squares in a triangle

## Source and exact scope

In the MathOverflow problem *A Variant of the Malfatti Problem*, Nandakumar R asks whether successively taking a largest regular $m$-gon from a triangle maximizes the combined area of three such polygons, and whether an even side count is enough to guarantee optimality. [MathOverflow problem](https://mathoverflow.net/questions/402411)

The proposition refuted here is the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6). It represents a regular $m$-gon as the convex hull of $m$ equally spaced points on a circle of positive radius in the complex plane. A packing consists of three such polygons in the closed triangle with pairwise disjoint interiors, allowing boundary contact. At each step the greedy rule permits any maximum-area polygon that fits in the triangle and has interior disjoint from the interiors of earlier choices. Since polygon boundaries have area zero, the sum of the three areas is the area covered. In a fixed triangle with nonempty interior, maximizing that sum is equivalent to maximizing the fraction covered.

In the triangle used here, three successive largest-square choices cover less of the triangle than another packing of three squares. This answers both regular-polygon questions in the negative, since squares have an even number of sides. The problem also raises separate questions about disks.

**Counterexample.** Let $V$ denote planar volume, and let $T=\operatorname{conv}\{a,b,c\}$ for $a,b,c\in\mathbb C$. The following universal assertion is false. For every natural number $m\ge3$, every such $T$ with nonempty interior, every ordered greedy packing $P=(P_0,P_1,P_2)$ of regular $m$-gons in $T$, and every ordered packing $Q=(Q_0,Q_1,Q_2)$ of regular $m$-gons in $T$, the total volumes satisfy

$$
\sum_{i=0}^2 V(Q_i)\le\sum_{i=0}^2 V(P_i).
$$

The proof gives a greedy packing $G$ and a packing $Q$ with strictly larger total volume for $m=4$ and triangle vertices $(-1/2,0)$, $(1/2,0)$, and $(0,1)$.

## Proof

### Square coordinates and area

For $z,u\in\mathbb C$ let $S(z,u)$ be the convex hull of $z+u$, $z+iu$, $z-u$, and $z-iu$, where $i$ here denotes the imaginary unit. For $u\ne 0$ these are exactly the regular four-sided polygons in the statement. Indeed, at angle $\theta$ and radius $r>0$ the four offsets are $re^{i\theta}i^j$ for $j=0,1,2,3$, using $e^{i\pi/2}=i$. Conversely one can take $r=|u|$ and $\theta=\arg u$.

Let $B_0=[-1,1]^2$. The four corners of any closed rectangle generate it by convex hull, by interpolating first along the bottom and top edges and then between the resulting points. In particular $B_0=S(0,1+i)$. The affine map $w\mapsto z+cw$ with $c=u/(1+i)$ sends these corners to the corners of $S(z,u)$ and preserves convex hulls. For $u\ne0$ it is a homeomorphism with inverse $w\mapsto (w-z)/c$. Since the closure of the open box $(-1,1)^2$ is $B_0$, every such square is the closure of its interior.

Planar volume is translation invariant and an invertible real linear map scales it by the absolute value of its determinant. Complex multiplication by $c$ has real matrix with rows $(\Re c,-\Im c)$ and $(\Im c,\Re c)$, hence determinant $|c|^2$. Thus

$$
V(S(z,u))=\frac{|u|^2}{2}V(B_0).
$$

The factor $V(B_0)$ is positive because the box contains a nonempty open set, and finite because the box is compact. It follows that maximizing area is equivalent to maximizing $|u|^2$. The checked calculation uses volume valued in the extended nonnegative reals. All coefficients in this formula are finite and nonnegative.

### The two packings

Use the regions

$$
W(b,t)=\{(x,y): y\ge b,\ 2x+y\le t,\ -2x+y\le t\}.
$$

The specified triangle is $W(0,1)$. The region is convex and contains the three vertices. In the other direction, the inequalities give $0\le y\le1$ and $|x|\le(1-y)/2$. At $y=1$ the point is the top vertex. For $y<1$, the point is the convex combination of $(x/(1-y),0)$ and $(0,1)$ with weights $1-y$ and $y$. The first point belongs to the base segment. The point $(0,1/2)$ satisfies all the inequalities strictly and thus lies in the interior, since the defining linear functions are continuous. Lean machine-checked the three weak inequalities at each vertex and the three strict inequalities at $(0,1/2)$.

In the table each square is $S(z,u)$, and pairs denote real and imaginary coordinates.

| Square | Center $z$ | Offset $u$ | $\min y$ | $\max(2x+y)$ | $\max(-2x+y)$ | $\lvert u\rvert^2$ |
| --- | --- | --- | --- | --- | --- | --- |
| $G_0$ | $(0,1/4)$ | $(1/4,1/4)$ | $0$ | $1$ | $1$ | $1/8$ |
| $G_1$ | $(0,5/8)$ | $(1/8,1/8)$ | $1/2$ | $1$ | $1$ | $1/32$ |
| $G_2$ | $(1/3,1/12)$ | $(1/12,1/12)$ | $0$ | $1$ | $-1/3$ | $1/72$ |
| $Q_0$ | $(1/18,1/3)$ | $(-1/3,1/9)$ | $0$ | $1$ | $1$ | $10/81$ |
| $Q_1$ | $(-5/18,1/9)$ | $(1/9,1/9)$ | $0$ | $-1/9$ | $1$ | $2/81$ |
| $Q_2$ | $(1/42,5/7)$ | $(1/21,1/7)$ | $4/7$ | $1$ | $1$ | $10/441$ |

For a linear function $f$, the extrema here are $f(z)\pm\max(|f(u)|,|f(iu)|)$, since extrema on the convex hull are attained at corners. For both packings, Lean checks that the offset at each of the three indices $0,1,2$ has nonzero real part. Lean verifies all three containment inequalities $y\ge0$, $2x+y\le1$, and $-2x+y\le1$ at each of the four corners of all six squares. Convexity of the triangular region then gives containment.

For each pair in a packing the next table gives a separating line $f=s$. The maximum on the first square is at most $s$, and the minimum on the second is at least $s$.

| First square | Second square | $f$ | $s$ | Maximum on first | Minimum on second |
| --- | --- | --- | --- | --- | --- |
| $G_0$ | $G_1$ | $y$ | $1/2$ | $1/2$ | $1/2$ |
| $G_0$ | $G_2$ | $x$ | $1/4$ | $1/4$ | $1/4$ |
| $G_2$ | $G_1$ | $y$ | $1/2$ | $1/6$ | $1/2$ |
| $Q_1$ | $Q_0$ | $2x+y$ | $-1/9$ | $-1/9$ | $-1/9$ |
| $Q_0$ | $Q_2$ | $-x+2y$ | $7/6$ | $7/6$ | $7/6$ |
| $Q_1$ | $Q_2$ | $y$ | $1/2$ | $2/9$ | $4/7$ |

For each of the six pairs in the table, Lean verifies $f\le s$ at all four corners of the first square and $s\le f$ at all four corners of the second. Convexity extends the inequalities to the whole squares. For a nonzero linear function $f$, any neighborhood of a point with $f=s$ contains points on both sides of the line, by moving in a direction on which $f$ is nonzero. Therefore the interiors of the two closed half-planes lie in the opposite strict half-planes, and the interiors of the squares are disjoint. Lean uses the equivalent open-map property of the surjective linear function $f$. Among the nine ordered pairs of indices in $\{0,1,2\}^2$, the three pairs $j<i$ are $(0,1),(0,2),(1,2)$. These are exactly the pairs required for each packing. Lean checks the index comparisons by finite case splits, and computes $0<1$, $0<2$, and $1<2$ when using the earlier-square constraints for greediness.

### Bounds for squares at any orientation

We prove two bounds. In $W(b,t)$ with $t\ge b$, a contained square has $|u|^2\le (t-b)^2/8$. The side regions

$$
\begin{aligned}
L(k,b,t)&=\{(x,y): x\le-k,\ y\ge b,\ -2x+y\le t\},\\
R(k,b,t)&=\{(x,y): x\ge k,\ y\ge b,\ 2x+y\le t\}
\end{aligned}
$$

each give $|u|^2\le(t-b-2k)^2/18$ when $t-b-2k\ge0$.

Multiplying $u$ by $i$ permutes the corners without changing $|u|^2$. After quarter turns write the offset as $(a,d)$ with $a,d\ge0$, and put $A=\max(a,d)$, $B=\min(a,d)$. The least vertical offset and the least horizontal offset from the center are both $-A$, and the greatest horizontal offset is $A$. Let $M_+$ and $M_-$ be the maximum offsets of $2x+y$ and $-2x+y$, respectively. Direct substitution gives

$$
M_+=\max(|2a+d|,|a-2d|),\qquad
M_-=\max(|d-2a|,|a+2d|).
$$

If $a\ge d$, then $M_+\ge2A+B$ and $M_-$ is at least each of $A+2B$ and $2A-B$. If $d\ge a$, the same estimates hold with $M_+$ and $M_-$ interchanged. In particular, both maxima are at least each of $A+2B$ and $2A-B$.

For $W(b,t)$ the center $(x_0,y_0)$ must satisfy $y_0\ge b+A$ and $\pm2x_0+y_0\le t-M_\pm$. Adding the two sloping wall inequalities and applying the lower bound on $y_0$ gives $2A+M_++M_-\le2(t-b)$. With $H=t-b$, the estimates on the maxima yield

$$
5A+3B\le2H,\qquad 6A\le2H.
$$

For $R(k,b,t)$ the center must satisfy $x_0\ge k+A$ and $y_0\ge b+A$, so $3A+M_+\le t-b-2k$. For $L(k,b,t)$ use $-x_0\ge k+A$ to obtain the same inequality with $M_-$. With $H=t-b-2k$ either side therefore gives

$$
4A+2B\le H,\qquad 5A-B\le H.
$$

Put $p=A+B$ and $q=A-B$, so $0\le q\le p$ and $p^2+q^2=2|u|^2$. In the triangle the two inequalities read $4p+q\le2H$ and $3(p+q)\le2H$. If $2q\le p$, then

$$
(4p+q)^2-16(p^2+q^2)=q(8p-15q)\ge0.
$$

Squaring the first bound, whose sides are nonnegative, gives $|u|^2\le H^2/8$. If $2q>p$, then

$$
5(p+q)^2-9(p^2+q^2)=2(2q-p)(2p-q)\ge0.
$$

The second bound gives $9(p^2+q^2)\le5(p+q)^2\le20H^2/9$, so $|u|^2\le10H^2/81\le H^2/8$.

For the side regions the inequalities become $3p+q\le H$ and $2p+3q\le H$. If $2q\le p$, use

$$
(3p+q)^2-9(p^2+q^2)=q(6p-8q)\ge0.
$$

If $2q>p$, use

$$
(2p+3q)^2-9(p^2+q^2)=p(12q-5p)\ge0.
$$

Each case gives $9(p^2+q^2)\le H^2$, as required. These identities and sign checks give the polynomial inequality steps in the checked bounds.

### Greedy maximality and strict improvement

In $W(b,b+4k)$ for $k>0$, the square with center $(0,b+k)$ and offset $(k,k)$ is the rectangle $[-k,k]\times[b,b+2k]$. Consider another contained square with interior disjoint from the interior of this central square. Its interior misses the entire central square, since its interior is open and the central square is the closure of its interior. In $W(b,b+4k)$, a point on $x=\pm k$ must have $b\le y\le b+2k$ and thus belongs to the central square. The other square's interior is convex, hence connected. By the intermediate value property of the continuous $x$ coordinate, it lies entirely in $x<-k$, entirely in $x>k$, or entirely in $-k<x<k$. In the middle strip its interior must have $y>b+2k$ to avoid the central square. Taking closures gives containment of the whole other square in $L(k,b,b+4k)$, $R(k,b,b+4k)$, or $W(b+2k,b+4k)$, respectively.

Apply these bounds to the three choices in order.

1. In $W(0,1)$ every square satisfies $|u|^2\le1/8$, which $G_0$ attains.
2. With $G_0$ placed, take $b=0$ and $k=1/4$ in the preceding split. A candidate in either side region has $|u|^2\le(1/2)^2/18=1/72$. A candidate in the upper triangle $W(1/2,1)$ has $|u|^2\le(1/2)^2/8=1/32$. The feasible square $G_1$ attains the larger bound.
3. With both squares placed, a candidate in either of the first side regions still satisfies $|u|^2\le1/72$. In $W(1/2,1)$ the square $G_1$ is central with $b=1/2$ and $k=1/8$. Applying the split again gives a bound of $(1/4)^2/18=1/288$ in either new side region and $(1/4)^2/8=1/128$ in the new upper triangle. Thus every candidate has $|u|^2\le1/72$, and the feasible square $G_2$ attains this bound.

The height substitutions, comparisons, and squared offset evaluations for these three stages were machine-checked by exact rational arithmetic. The area formula now proves that $G$ is greedy against every feasible choice at each stage. The competing packing $Q$ has larger total area. After factoring out $V(B_0)$, the machine-checked comparison sums the three coefficients $|u|^2/2$ in each packing and gives

$$
\frac12\left(\frac18+\frac1{32}+\frac1{72}\right)
=\frac{49}{576}
<\frac{113}{1323}
=\frac12\left(\frac{10}{81}+\frac2{81}+\frac{10}{441}\right).
$$

Since $V(B_0)$ is positive and finite, this strict inequality persists for the volumes. Taking $m=4$, the three specified vertices, $P=G$, and the packing $Q$ contradicts the asserted universal inequality.

## Lean statements

- `OMA.S_mo_402411.main` is the universal proposition refuted here. The definitions `OMA.S_mo_402411.regularPolygon`, `OMA.S_mo_402411.IsRegularPolygon`, `OMA.S_mo_402411.Fits`, `OMA.S_mo_402411.IsPacking`, and `OMA.S_mo_402411.IsGreedy` specify the polygons, admissible placements, packings, and greedy choices. [Lean statement](statement.lean)
- `MalfattiFour.triangle_wedge` identifies the vertex hull with $W(0,1)$, and `MalfattiFour.triangle_int` gives its nonempty interior. `MalfattiFour.regular_iff_sq` identifies the regular four-sided polygons with the nondegenerate squares in the proof. `MalfattiFour.square_dense` and `MalfattiFour.square_volume` give the closure and volume formulas.
- `MalfattiFour.G` and `MalfattiFour.Q` define the two triples. `MalfattiFour.pack_three` turns containment, nondegeneracy, and the three pairwise interior disjointness checks into the packing condition.
- `MalfattiFour.wedge_bound`, `MalfattiFour.left_bound`, and `MalfattiFour.right_bound` bound the squared offset in the three regions. `MalfattiFour.square_split` gives the three containment alternatives after placement of a central square. `MalfattiFour.g_max` applies the bounds at each of the three steps, and `MalfattiFour.g_greedy` proves that $G$ is greedy.
- `MalfattiFour.q_better` proves the strict comparison of total volumes. `OMA.disproof` proves the negation of the proposition stated by `OMA.S_mo_402411.main`. [Lean proof](proof.lean)
