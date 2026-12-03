# Counterexample to optimality of equatorial parallel cylinder bundles at length $\sqrt{2}$

## Source and exact scope

Joseph O’Rourke’s MathOverflow problem proposes that parallel bundles are optimal for lengths $L\in[\sqrt{2},2]$ and small radii. Q1 asks whether a packing at $L=\sqrt{2}$ can fit more cylinders than the bundle obtained from an optimal disk packing. The problem also asks about the limit as the radius tends to zero at fixed length (Q2) and about possible phase transitions as the length tends to zero at fixed radius (Q3). [MathOverflow problem](https://mathoverflow.net/questions/382533)

Statement credited to @lozeio. The upstream Lean repository records the statement at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

A cylinder of length $L$ and radius $r$ with midpoint $c$ and unit axis $u$ consists of points $p$ satisfying
$$
|(p-c)\cdot u|\le L/2,
\qquad
\|(p-c)-((p-c)\cdot u)u\|\le r.
$$
A packing is a finite family of such closed cylinders in the closed unit ball in $\mathbb R^3$, with pairwise disjoint interiors. Boundary contact is allowed. An equatorial parallel bundle has one common unit axis $u$ and all midpoints in the plane through the origin perpendicular to $u$. At length $\sqrt{2}$ these bundles and packings of radius-$r$ disks inside a disk of radius $1/\sqrt{2}$ have the same achievable counts.

The upstream declaration proposes that each length in $[\sqrt{2},2]$ has a positive radius threshold below which equatorial parallel bundles can match every achievable finite count for $0<r<2$. The proof refutes this at length $\sqrt{2}$, where radii at which another packing beats the best equatorial bundle occur arbitrarily close to zero. These give instances of Q1 for the disk-packing benchmark. The fixed-length limit in Q2 and the possible fixed-radius phase transitions in Q3 lie outside the result.

**Counterexample.** There exists a real length $L\in[\sqrt{2},2]$ such that for every real $\varepsilon>0$ there exist a real radius $r$ with $0<r<2$ and $r<\varepsilon$ and a natural number $n$ with the following property. There is a packing of $n$ cylinders of length $L$ and radius $r$ in the closed unit ball. No unit vector $u$ and family of $n$ midpoints $d_i$ with $d_i\cdot u=0$ for all $i$ give a packing of cylinders of the same length and radius with common axis $u$. The proof takes $L=\sqrt{2}$.

## Proof

Set $h=\sqrt{2}/2$. Then $2h=\sqrt{2}$, $h>0$, and $h^2=1/2$. Also $h\le 71/100$ because $(71/100)^2>1/2$ and both quantities being compared before squaring are positive. In particular $2h\le 2$.

### Equatorial bundles and disk packings

For length $2h$ and radius $r>0$, a point belongs to a cylinder along a coordinate axis exactly when its absolute axial coordinate difference from the midpoint is at most $h$ and the sum of its squared transverse coordinate differences from the midpoint is at most $r^2$. The finite check ranges over the three axis indices $0,1,2$ of `Fin 3`. For each of them, Lean verifies that the two selected indices differ from the axis index and that the squared radial norm is the sum of the two squared differences in the selected coordinates. The ordered transverse pairs are $(1,2)$, $(0,2)$, and $(0,1)$, respectively.

Call a family of radius-$r$ disks with centers $(a_i,b_i)$ a disk packing if the disks lie in $x^2+y^2\le 1/2$ and distinct centers have distance at least $2r$. Suppose an equatorial parallel bundle of cylinders of length $2h$ and radius $r>0$ is given. Extend its common unit axis to an orthonormal basis, and order the basis so that the axis is last. The coordinate map in this basis is a linear isometry onto $\mathbb R^3$. It preserves the inner products and norms in the cylinder definition and maps the unit ball onto itself. As a homeomorphism it carries interiors to interiors, so the transformed cylinders still form a packing. Their midpoints now have coordinates $(a_i,b_i,0)$ and their axes point along the $z$-axis.

For every $(x,y)$ in the disk about $(a_i,b_i)$, the point $(x,y,h)$ lies on the top face of the corresponding cylinder. Ball containment gives $x^2+y^2+h^2\le 1$, hence $x^2+y^2\le 1/2$. If two disk centers had distance less than $2r$, their midpoint at height zero would have radial distance less than $r$ from both axes and axial distance $0<h$ from both midpoints. Strict axial and radial inequalities define an open subset of each cylinder, by continuity, so this point would belong to both interiors. This proves the required disk separation.

An interior point of a coordinate-axis cylinder must have radial distance strictly less than $r$. At radial distance $r>0$, adding any positive multiple of the radial displacement would increase that distance beyond $r$, even for arbitrarily small multiples. For two cylinders along the same coordinate axis, let $a$ and $b$ be their projected midpoints. If their interiors shared a point with projection $p$, both $\|p-a\|$ and $\|p-b\|$ would be strictly less than $r$. The identity
$$
2(\|p-a\|^2+\|p-b\|^2)=\|a-b\|^2+\|2p-a-b\|^2
$$
then gives $\|a-b\|^2<4r^2$. Consequently, projected midpoint separation of at least $2r$ suffices for disjoint interiors.

Conversely, from a disk packing take the cylinders with midpoints $(a_i,b_i,0)$ and unit axes along $z$. Every point of each cylinder satisfies $x^2+y^2\le 1/2$ by disk containment and $z^2\le h^2=1/2$ by the axial bound. The disk separation gives disjoint interiors by the preceding test. This identifies the optimal disk count with the optimal equatorial bundle count.

### Counting disks

For integers $p,q\ge 0$, a half-open rectangle of width $pr$ and height $qr$ contains at most $pq$ disk centers whose pairwise distances are at least $2r$. For a rectangle with lower left corner $(A,B)$, assign a center $(a,b)$ to
$$
\left(\left\lfloor\frac{a-A}{r}\right\rfloor,
      \left\lfloor\frac{b-B}{r}\right\rfloor\right).
$$
Since $r>0$, the half-open bounds put these indices in $0\le i<p$ and $0\le j<q$. The defining inequalities for the floor show that two centers assigned to the same cell differ by less than $r$ in each coordinate. Their squared distance is then less than $2r^2<(2r)^2$. The assignment is therefore injective.

Suppose $M$ is a positive integer with $Mr=1$. Every center in a disk packing satisfies $a_i^2+b_i^2\le 1/2$, by applying containment at the center itself. In particular $|a_i|,|b_i|<1$. The rectangle $[-1,1)\times[-1,1)$ therefore bounds the total count by $(2M)^2$. The centers with
$$
\tfrac12<|a_i|<\tfrac12+3r
$$
lie in two strips. On the positive side use the half-open interval $[1/2,1/2+3r)$ for the first coordinate, and on the negative side use $[-1/2-3r,-1/2)$. In each strip the second coordinate lies in $[-1,1)$. The rectangle bound gives at most $3(2M)$ centers in each strip and at most $12M$ in total.

### Constructing a packing with one more cylinder

Suppose $0<r\le 1/1000$ and positive integers $M,N$ satisfy $Mr=1$, $Nr=1/1000$, and $12M<N^2$. Start with any disk packing of $n$ disks. Make the following cylinders, all of length $2h$ and radius $r$:

- For $|a_i|\le 1/2$, use a cylinder parallel to the $z$-axis at midpoint $(a_i,b_i,s_i)$, where $s_i=-1/10$ if $|b_i|\le 1/10$ and $s_i=0$ otherwise.
- For $|a_i|\ge 1/2+3r$, use a cylinder parallel to the $y$-axis at midpoint $(a_i,0,b_i)$. Omit the centers in the two intervening strips.
- For each pair of integers $0\le j,k<N$, add a cylinder parallel to the $x$-axis at midpoint $(0,3jr,2/3+3kr)$.

Write $(Y,Z)$ for the last two coordinates of a grid midpoint. Because $Nr=1/1000$, we have $0\le Y\le 3/1000$ and $2/3\le Z\le 2/3+3/1000$. To verify ball containment, use that a coordinate-axis cylinder consists of points with axial displacement at most $h$ in absolute value and transverse displacement at most $r$ in Euclidean norm.

For a $z$-cylinder with $s_i=0$, the disk bound gives $x^2+y^2\le 1/2$ and the axial bound gives $z^2\le h^2$. For a shifted $z$-cylinder, $|a_i|\le 1/2$ and $|b_i|\le 1/10$ give $|x|\le 501/1000$ and $|y|\le 101/1000$. Also $|z|\le h+1/10\le 81/100$. The sum of the squares of these bounds is $917302/1000000<1$. For a $y$-cylinder, the original disk bound in the transverse $(x,z)$ coordinates gives $x^2+z^2\le 1/2$, and the axial bound gives $y^2\le h^2$. Finally, for an $x$-cylinder, $|x|\le h$, $|y|\le 3/1000+r\le 1/100$ and $|z|\le 2/3+3/1000+r\le 68/100$. Here the squared norm is at most $1/2+(1/100)^2+(68/100)^2=9625/10000<1$.

Within the $z$-family and within the $y$-family, the projected midpoint distances are the original disk-center distances. Within the $x$-family, distinct grid points differ by at least $3r$ in some transverse coordinate. The parallel-cylinder test therefore applies within each family. For the three pairs of different families, the following bounds separate even the closed cylinders.

- A $z$-cylinder has $|x|\le 1/2+r$, and a $y$-cylinder has $|x|\ge 1/2+3r-r=1/2+2r$. The bounds are strictly separated since $r>0$.
- An unshifted $z$-cylinder has $|b_i|>1/10$, so its points satisfy $|y|>1/10-r\ge 99/1000$. An $x$-cylinder has $|y|\le 3/1000+r\le 4/1000$. A shifted $z$-cylinder instead has $z\le h-1/10\le 61/100$, while an $x$-cylinder has $z\ge 2/3-r\ge 2/3-1/1000>61/100$.
- A $y$-cylinder has $|x|\ge 1/2+2r\ge 1/2$. Since $x^2+z^2\le 1/2$, it has $|z|\le 1/2$. An $x$-cylinder has $z\ge 2/3-1/1000>1/2$.

The three conditions on $|a_i|$ partition the disk centers. If $d$ centers were discarded, the new packing has $n-d+N^2$ cylinders. Since $d\le 12M<N^2$, at least $n+1$ cylinders are available. Keeping any $n+1$ preserves the unit axes, containment, and disjointness.

### Defeating every positive threshold

Given $\varepsilon>0$, choose an integer $N>\max(12000,1/\varepsilon)$, for instance the floor of that maximum plus one. Set $M=1000N$ and $r=1/M$. The positivity of $\varepsilon$ and $M>1/\varepsilon$ give $0<r<\varepsilon$. We have $r\le 1/1000<2$, $Mr=1$, $Nr=1/1000$, and $12M=12000N<N^2$.

The Lean proof assumes the upstream assertion, applies it at length $2h=\sqrt{2}$ to obtain the threshold $\varepsilon$, and uses the radius just chosen. Start with the empty disk packing. From a disk packing of size $n$, the construction gives a packing of $n+1$ cylinders. The assumed matching property gives an equatorial bundle of the same size, from which we extract a disk packing of size $n+1$. Induction gives a disk packing of size $(2M)^2+1$, contradicting the rectangle bound.

To describe a witness for any given $\varepsilon>0$, start from a disk packing of maximum count at the chosen radius. The achievable counts include zero and are bounded by $(2M)^2$, so their maximum is itself achieved. If it is $m$, the midpoint formulas and the containment and separation checks give a packing after retaining $m+1$ of the resulting cylinders. Any equatorial bundle of $m+1$ cylinders would yield $m+1$ disks, contrary to the choice of $m$. The witness therefore has $n=m+1$ cylinders.

## Lean statements

- `OMA.S_mo_382533.cylinder` defines the closed cylinder by axial and radial inequalities. `OMA.S_mo_382533.IsPacking` requires unit axes, containment in the closed unit ball, and pairwise disjoint interiors. `OMA.S_mo_382533.main` is the upstream assertion about matching every achievable count by an equatorial parallel bundle. [Lean statement](statement.lean)
- `Cylinder382533.axis_frame` puts a unit axis in the third coordinate direction by a linear isometry. `Cylinder382533.map_packing` preserves packings under such maps. `Cylinder382533.DiskPacking` states disk containment and center separation, and `Cylinder382533.extract_disks` derives those conditions from an equatorial bundle when $h>0$, $h^2=1/2$, and $r>0$.
- In the namespace `Cylinder382533`, `mem_tube`, `strict_mem`, and `strict_radial` connect cylinder membership and interior membership to coordinate inequalities. `same_axis` gives the parallel separation test. `z_tube`, `y_tube`, and `x_tube` establish ball containment for the three families. `tubes_zy`, `tubes_zx`, and `tubes_yx` establish disjoint interiors across families, and `grid_spacing` bounds the separation between distinct grid coordinates.
- In the same namespace, `cells` bounds the coordinate difference within one cell, and `rectangle_count` bounds the number of separated centers in a half-open rectangle. `count_all` bounds a whole disk packing by $(2M)^2$, and `count_discarded` bounds the number in the two discarded strips by $12M$. `add_cylinders` constructs a packing of $n+1$ cylinders from $n$ disks under the stated half-length, radius, and grid hypotheses.
- `OMA.disproof` proves the negation of the type of `OMA.S_mo_382533.main`, using the radius choice, cylinder construction, and induction at length $\sqrt{2}$. [Lean proof](proof.lean)
