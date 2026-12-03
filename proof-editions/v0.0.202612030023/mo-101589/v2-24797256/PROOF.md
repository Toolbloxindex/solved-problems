# The planar convex-support and convex-polygon minima are attained

## Source and exact scope

In 2012 Anton Sukhinov posed a problem about approximating an integrable function $f$ on the plane, with $0\le f\le 1$ and $f(x,y)=0$ whenever $x^2+y^2\ge R$, by a binary function with convex support. The objective is the integral of the absolute error over $x^2+y^2<R$. The problem also asks for a convex polygon minimizing a weighted membership error on finitely many given points. [MathOverflow problem 101589](https://mathoverflow.net/questions/101589)

The source asks how to find a minimizer in each setting. The statement credited to @TeranUpchurch establishes existence in both settings. In the continuous part it uses Lebesgue measure and the stated $L^1$ objective, and takes $R$ to be an arbitrary real number. Support means the pointwise set $\{q:c(q)\ne 0\}$, so a convex-support binary function is the indicator of a convex set, which may be empty or nonclosed. In the discrete part the points are indexed without repetition, and a polygon is the convex hull of a finite set of points of the plane. Membership includes the boundary, and the empty set, singletons, and segments are allowed. The theorem asserts attainment under these conventions. The discrete part of the proof selects a minimizing realized membership pattern by finiteness, and the continuous part uses compactness to obtain a minimizer.

**Theorem.** For $R\in\mathbb R$ write $D_R=\{(x,y)\in\mathbb R^2:x^2+y^2<R\}$. For every such $R$ and every Lebesgue-integrable $f\colon\mathbb R^2\to\mathbb R$ with $0\le f(q)\le 1$ for every $q$ and $f=0$ on $\mathbb R^2\setminus D_R$, there exists a binary function $c\colon\mathbb R^2\to\{0,1\}$ with convex support such that for every binary $t\colon\mathbb R^2\to\{0,1\}$ with convex support,
$$
\int_{D_R}|f(q)-c(q)|\,dq\le \int_{D_R}|f(q)-t(q)|\,dq.
$$
Also, for every $N\in\mathbb N$, every injective family $(p_i)_{i\in I}$ of points in $\mathbb R^2$ indexed by $I=\{0,\ldots,N-1\}$, and every family $(v_i)_{i\in I}$ of real weights with $0\le v_i\le 1$ for every $i$, there exists a finite set $S\subseteq\mathbb R^2$ such that for every finite set $T\subseteq\mathbb R^2$,
$$
E(\operatorname{conv} S)\le E(\operatorname{conv} T),
\qquad
E(P)=\sum_{i\in I:\,p_i\in P}(1-v_i)+\sum_{i\in I:\,p_i\notin P}v_i.
$$
Here $I$ is empty when $N=0$.

## Proof

### Hausdorff limits of convex compact sets

Use the product norm $\|(x,y)\|=\max(|x|,|y|)$ on the plane. The Hausdorff metric $d_H$ on nonempty compact sets has the following property. If $d_H(A,B)<\delta$, every point of $A$ has a point of $B$ within distance $\delta$, and vice versa. This follows from the Hausdorff distance bound on the distance from a point in either set to the other set. The nonempty compact sets here are bounded, so the distance is finite.

The convex members form a closed subset of this metric space. Suppose $A$ is in their closure, take $x,y\in A$, and let $a,b\ge 0$ with $a+b=1$. Given $\varepsilon>0$, choose a convex nonempty compact set $B$ with $d_H(A,B)<\varepsilon/2$. Choose $x',y'\in B$ within $\varepsilon/2$ of $x,y$, respectively. Then $z'=ax'+by'$ belongs to $B$. The triangle inequality and homogeneity of the norm give
$$
\|ax+by-z'\|\le a\|x-x'\|+b\|y-y'\|\le\varepsilon/2.
$$
There is a point of $A$ at distance less than $\varepsilon/2$ from $z'$, hence less than $\varepsilon$ from $ax+by$. Since $A$ is closed, $ax+by\in A$.

We also need stability of membership away from the boundary. First consider a ball $B(x,r)$ with $r>0$ and a closed convex set $B$ such that each point of the ball is within $r/4$ of some point of $B$. If $x\notin B$, the geometric Hahn–Banach separation theorem for a closed convex set and an exterior point gives a continuous real linear functional $L$ and a real number $u$ with $L(y)<u<L(x)$ for every $y\in B$. For each $w$ with $\|w\|<r$, choose $y\in B$ within $r/4$ of $x+w$. Then
$$
L(w)=L(x+w-y)+L(y)-L(x)<\|L\|r/4
$$
by the operator norm bound and strict separation. For any nonzero vector $v$, put $a=r/(2\|v\|)>0$ and apply this inequality to both $av$ and $-av$, which have norm $r/2$. It follows that $a|L(v)|\le\|L\|r/4$, so $|L(v)|\le (\|L\|/2)\|v\|$. The bound also holds at $v=0$. Thus $\|L\|\le\|L\|/2$ and $L=0$. The approximation hypothesis provides a point of $B$ near $x$, so strict separation by the zero functional is impossible. This proves $x\in B$.

Now fix a nonempty compact limit set $K$ and a point $x$ off its boundary. If $x\in K$, it lies in the interior, so some ball $B(x,r)$ with $r>0$ is contained in $K$. Every nonempty convex compact set $B$ with $d_H(B,K)<r/4$ meets the preceding approximation hypothesis, and therefore contains $x$. If $x\notin K$, choose $r>0$ with $B(x,r)$ disjoint from $K$, using closedness of $K$. Any nonempty compact $B$ with $d_H(B,K)<r$ must omit $x$, since membership would give a point of $K$ within $r$ of $x$. In either case the indicators agree at $x$ for all sufficiently close convex compact sets.

### Continuity and attainment of the integral

Write $\mathbf 1_A$ for the indicator of a set $A$. Mathlib's planar instance of the convex-boundary theorem for additive Haar measure gives Lebesgue measure zero to the boundary of every convex set in the plane, including sets with empty interior. A convex set differs from its closure only on this null boundary, so its indicator is measurable for completed Lebesgue measure.

For any measurable set $D$ of finite Lebesgue measure, the map
$$
K\longmapsto\int_D|f-\mathbf 1_K|
$$
is continuous on the nonempty convex compact sets with the Hausdorff metric. Indeed, fix such a set $K$. Its boundary is null, also for Lebesgue measure restricted to $D$. At every point off that boundary the preceding membership argument gives eventual equality of the indicators as convex compact sets tend to $K$. All the integrands are almost everywhere strongly measurable for the restricted measure. Integrability gives this property for $f$, and closedness gives measurability of the indicators of compact sets. The bound $0\le f\le 1$ gives $|f-\mathbf 1_B|\le 1$ for each such competitor $B$, and the constant $1$ is integrable on $D$. Dominated convergence therefore gives continuity within this class.

Take $D=D_R$ and let $C$ be the closed ball of radius $|R|+1$ about the origin in the product norm. This is a compact convex set containing the origin. For each coordinate $s$ of a point in $D$, we have $s^2<R$ because the other squared coordinate is nonnegative. The bound $|s|\le s^2+1$ follows from $s^2+1\ge 2|s|$, which follows by squaring $|s|-1$. Thus $|s|\le |R|+1$ and $D\subseteq C$. The set $D$ is open by continuity of the sum of squares. Its measure is finite since it lies in $C$ and Lebesgue measure is finite on compact sets. This reasoning also applies when $D$ is empty.

The family of nonempty compact subsets of $C$ is compact in the ambient Hausdorff metric. The imported compactness theorem for the space of nonempty compact subsets of a compact metric space applies to $C$ with its induced metric. Inclusion into the plane induces an isometry on these spaces of compact sets, since the distances used in the Hausdorff metric are unchanged. Its image is exactly the family in question. In particular, a nonempty compact set of the plane contained in $C$ lifts to a nonempty closed subset of the compact space $C$, and is compact there. Intersecting the ambient family with the closed class of convex members gives a compact family $\mathcal F$ of nonempty convex compact subsets of $C$. The singleton $\{0\}$ belongs to $\mathcal F$. The continuous cost attains its minimum on $\mathcal F$ by the extreme value theorem. Let $K$ attain it.

To compare $\mathbf 1_K$ with any admissible $t$, set $A=\{q:t(q)\ne 0\}\cap C$. This is convex, and $t=\mathbf 1_A$ on $D$ since $t$ is binary and $D\subseteq C$. The closure $\overline A$ is convex and lies in the closed set $C$. Off the null boundary of $A$, a point of $\overline A$ lies in the interior of $A$, so $\mathbf 1_{\overline A}=\mathbf 1_A$ almost everywhere. Consequently $\mathbf 1_{\overline A}$ and $t$ have the same cost on $D$. If $\overline A$ is nonempty, it belongs to $\mathcal F$, being a closed subset of $C$. If it is empty, its indicator has the same cost as $\mathbf 1_{\{0\}}$, since a singleton has Lebesgue measure zero. In either case minimality on $\mathcal F$ bounds the cost of $\mathbf 1_K$ by that of $t$. The support of $\mathbf 1_K$ is $K$, so this proves the continuous part. The proof uses integrability and the pointwise bounds on $f$, and works for the asserted class with the additional vanishing hypothesis.

### Attainment for finitely many weighted points

For a plane set $P$, let $J(P)=\{i\in I:p_i\in P\}$. Its cost depends only on this set of indices, since the indices outside $P$ form $I\setminus J(P)$. Consider the collection of subsets of $I$ realized as $J(\operatorname{conv} T)$ for some finite $T\subseteq\mathbb R^2$. This collection is finite because $I$ is finite, and it is nonempty because $T=\varnothing$ supplies one member. The function
$$
J\longmapsto \sum_{i\in J}(1-v_i)+\sum_{i\in I\setminus J}v_i
$$
has a minimum on this finite collection. Choose a minimizing member and a finite $S$ that realizes it. For each finite $T$ its realized subset is in the collection, so its cost is at least that of $\operatorname{conv} S$. This proves the discrete part. Finiteness of the collection suffices even without injectivity and the weight bounds, so it applies in particular under both hypotheses of the theorem.

## Lean statements

- `OMA.S_mo_101589.IsConvexBinary` requires pointwise binary values and convex support. `OMA.S_mo_101589.objective` defines the integral over $D_R$, and `OMA.S_mo_101589.discreteCost` defines the sum over indices inside and outside the given set.
- `MO101589Proof.exists_near_of_dist_lt` gives pointwise approximation from a Hausdorff distance bound. `MO101589Proof.isClosed_convex_compacts` says the nonempty convex compact sets form a closed class in the Hausdorff metric.
- `MO101589Proof.ball_center_mem_of_approx` puts a ball's center in a closed convex set that approximates the ball within one quarter of its radius. `MO101589Proof.eventually_mem_iff` gives eventual agreement of membership off the boundary of a Hausdorff limit.
- `MO101589Proof.isCompact_compact_subsets` proves compactness of the family of nonempty compact subsets of a fixed compact set. `MO101589Proof.binary` defines an indicator, and `MO101589Proof.binary_convex` verifies that the indicator of a convex set is admissible.
- `MO101589Proof.ae_off_frontier` gives almost-everywhere avoidance of a convex set's boundary, and `MO101589Proof.continuous_cost` gives continuity of the integral cost on the nonempty convex compact sets.
- `MO101589Proof.continuous_minimum` proves continuous attainment without the support restriction on $f$. `MO101589Proof.discrete_minimum` proves discrete attainment for all indexed point families and real weights.
- `OMA.S_mo_101589.main` states the conjunction under the hypotheses in the theorem above. `OMA.solution` proves that conjunction by applying the two attainment lemmas. [Lean statement](statement.lean) · [Lean proof](proof.lean)
