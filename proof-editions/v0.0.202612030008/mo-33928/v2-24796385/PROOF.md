# A $G_\delta$ counterexample in $\mathbb R^4$ whose nontrivial connected subsets are dense

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/33928) (2010).

**Counterexample.** There is an infinite connected $G_\delta$ set in $\mathbb R^4$ such that every connected subset with at least two points is dense in it. Every point of the set is also an accumulation point of each such subset. Indeed, removing the point from any relative open neighborhood leaves a nonempty relative open set, because a connected metric space with more than one point has no isolated points.

## Proof

### The space and its local coordinates

Let $S$ be the dyadic solenoid, the inverse limit of circles with bonding maps $z\mapsto z^2$. This is a compact connected metric space. For connectedness one can use the dense image of the line $t\mapsto(e^{2\pi i t/2^n})_{n\ge0}$. Each coordinate projection of this image is onto, and an open cylinder can be expressed using its highest coordinate.

Over a circle with one point removed, any coordinate projection of $S$ has a product chart $C\times I$, where $C=\{0,1\}^{\mathbb N}$ and $I$ is an open interval. Indeed an angle lift fixes the indicated coordinate and all earlier ones, and one binary choice at each successive square root determines the later coordinates. Fix a chart coming from coordinate zero, and identify its interval with $\mathbb R$.

A non-dense connected subset of $S$ must miss a value at some finite coordinate, since surjectivity at each coordinate would imply density. In the corresponding product chart it lies in one fiber, because the Cantor factor is totally disconnected. If it contains two points, its height projection contains an interval. Within this interval we can choose a smaller interval where the zeroth coordinate avoids the point omitted by the fixed chart. There it is also a vertical interval in the fixed chart, by connectedness and the local angle parametrization.

### The compact sets to remove

Use lexicographic order on $C$. Choose a countable dense sequence of distinct strings $p_j$ that are limits from both sides in this order, for example strings that eventually alternate. Put
$$
h(c)=\sum_{p_j<c}2^{-j-1}.
$$
For each rational $q$ and positive integer $N$, remove the part of the closed graph of $h+q$ with heights in $[-N,N]$. Here the closed graph means the closure of the actual graph. Denote the resulting compact set by $F_{q,N}$. Its intersection with each vertical fiber has at most two points. They can occur only at the two heights
$$
q+\sum_{p_j<c}2^{-j-1},\qquad q+\sum_{p_j\le c}2^{-j-1}.
$$
Indeed, a sufficiently long common prefix preserves comparisons with a given finite list of strings distinct from $c$. The remaining tail has arbitrarily small total weight. At each $p_j$ the two heights are distinct, and on fibers arbitrarily close on the appropriate side all graph heights approach the corresponding one-sided height. These properties also hold for the compact truncation, with the possibility of empty fibers.

Every open vertical interval meets some $F_{q,N}$, since it contains a rational translate of $h(c)$ and this translate lies in some truncation.

### Why the complement stays connected

A single cut $F=F_{q,N}$ cannot locally be the boundary between two disjoint open sets. More precisely, if $A,B$ are disjoint open sets covering $R\setminus F$ for some open region $R$, no point of $R$ lies in both closures. Work in a product rectangle in $R$. Suppose one fiber has a height $s$ in $A$ and a greater height $t$ in $B$. The same memberships hold on nearby fibers and at slightly inset heights $s',t'$ with $s<s'<t'<t$. Each of these fibers must have a cut point in $[s',t']$ by connectedness of an interval. Choose a jump fiber $p_j$ among them. By the one-sided behavior, its two limiting heights $l<r$ both belong to $[s',t']$. A height $w$ between $l$ and $r$ on the jump fiber avoids the cut. If it is in $A$, then nearby fibers on the low side have a point of $A$ at $w$ and a point of $B$ at $t$, yet all their cut heights are below $w$. If it is in $B$, nearby fibers on the high side have a point of $A$ at $s$ and a point of $B$ at $w$, yet all their cut heights are above $w$. Both conclusions contradict connectedness of the respective vertical interval. Exchanging $A,B$ covers the reversed order of heights. Thus each fiber in the rectangle meets at most one open set. At any proposed common closure point, choose another height on its fiber outside the cut. Membership of that height in one open set persists on nearby fibers and prevents the other open set from approaching the point. This proves the local claim. In the full solenoid it applies at points of the cut through the chart, and at points outside the cut it follows from closedness and the disjoint open cover there.

Set $W=S\setminus\bigcup_{q,N} F_{q,N}$. Each cut is compact in the chart and therefore closed in $S$. It is nowhere dense since it meets each interval fiber in at most two points. Baire’s theorem makes $W$ a dense $G_\delta$ in $S$, so $W$ is infinite. If $W$ were separated, the closures in $S$ of the two pieces would cover $S$. Their intersection $L$ would be nonempty by connectedness and would be contained in the union of the cuts. Baire's theorem on the closed set $L$ gives a nonempty relative open part of $L$ lying in one cut. In an ambient open neighborhood $R$ of a point in that part, the complements of the two closures are disjoint and cover $R$ off that cut. The point belongs to both their closures because each original piece avoids the closure of the opposite piece. This contradicts the local claim.

Any connected subset of $W$ with two points is dense in $S$, since otherwise it contains a vertical interval in the fixed chart, which meets a cut. It follows that it is dense in $W$.

### Placement in four dimensions

Embed $S$ in $\mathbb C^2$ by
$$
z\longmapsto\left(z_0,\sum_{n\ge0}3^{-n}z_n\right).
$$
The series converges uniformly. With the same zeroth coordinate, two distinct points first differ at an index $n\ge1$ where their roots are antipodal. The difference of that term has modulus $2\cdot3^{-n}$, while all later terms together contribute at most $3^{-n}$. This proves injectivity and hence a homeomorphism onto the compact image. A closed subset of Euclidean space is a $G_\delta$, so the image of $W$ remains a $G_\delta$ in $\mathbb R^4$ and has the claimed properties.

## Lean statements

- `OMA.S_mo_33928.main` states the proposed existence of an infinite connected subset with a missing accumulation point. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030015/results/mo-33928/statement.lean).
- `OMA.disproof` constructs the $G_\delta$ counterexample in four Euclidean dimensions. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030015/results/mo-33928/proof.lean).
