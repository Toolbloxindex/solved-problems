# Ergodicity with cofinite stabilizers gives an orbit of full measure

## Source and exact scope

The 2013 MathOverflow problem asks about a measurable action of a locally compact second-countable group on a standard probability space. The group is Hausdorff with its Borel structure, and the action is jointly measurable. A subgroup $H$ is cofinite here if the space of left cosets $G/H$, with the Borel structure of its quotient topology, carries a $G$-invariant probability measure. The conclusion means concentration on one actual orbit. [MathOverflow 141131](https://mathoverflow.net/questions/141131)

**Theorem.** Let $G$ be a locally compact second-countable Hausdorff topological group, $X$ a standard Borel space, and $\nu$ a probability measure on $X$. If a jointly measurable action of $G$ preserves $\nu$, is ergodic for $\nu$, and has cofinite stabilizers $G_x$ for $\nu$-almost every $x$, then there is $x\in X$ with $\nu(Gx)=1$.

## Proof

### A full-measure set that determines the invariant probability

Fix a Borel set $A\subseteq X$. In the real Hilbert space $L^2(\nu)$ take the classes having a Borel representative $f$ with $|f|\le1$ everywhere and $\int f\,d\rho=\rho(A)$ for every invariant probability $\rho$ on $X$. The set of classes is nonempty because it contains $\mathbf 1_A$. It is convex by linearity of the integral and the pointwise bound on a convex combination. Composition with $x\mapsto gx$ preserves this set and the $L^2(\nu)$ norm, by invariance of all the measures in its definition.

Its closure is nonempty, closed and convex, so it has a point of smallest norm by the projection theorem for Hilbert spaces. That point is unique by the parallelogram identity applied to any two minimizers and their midpoint. Each group translate is also a minimizer, hence the class is fixed by every $g\in G$. A measurable representative $f_0$ of the minimizer is thus invariant almost everywhere for each $g$. Its sublevel set at each rational threshold is invariant modulo $\nu$-null sets. Ergodicity makes each such set null or conull. Intersecting the resulting countably many full-measure conditions and using that rationals distinguish different real values shows that $f_0$ is constant almost everywhere.

Choose a sequence of classes in the convex set converging to the minimizer and take representatives with the stated bound and integral property. Convergence in $L^2(\nu)$ implies convergence in measure, so a subsequence $(f_n)$ converges $\nu$-almost everywhere to the constant. Dominated convergence for $\nu$ shows that the constant is $\nu(A)$. The entire subsequence still integrates to $\rho(A)$ for every invariant probability $\rho$.

Do this for a countable generating family of Borel sets closed under finite intersections and including $X$, which exists by standard Borelness. Let $S$ be a Borel conull set on which all the chosen limits hold; one may remove a Borel null superset of the union of the exceptional sets. If another invariant probability $\rho$ gives full measure to $S$, dominated convergence yields $\rho(A)=\nu(A)$ for every generating set $A$. Uniqueness of probability measures agreeing on a generating family closed under intersections gives $\rho=\nu$.

### Measurability of the orbit parametrization

We verify that an invariant probability on $G/G_x$ gives an invariant probability on $X$ concentrated on a Borel orbit. First $H=G_x$ is closed. Write $K=\overline H$. A Borel subset $E$ of $K$ invariant under right translation by $H$ agrees with an open set $U$ off a meager set, by the Baire property. For each $h\in H$, the translated open set $Uh^{-1}$ agrees with $U$ off a meager set and is therefore contained in $\overline U$; an open subset of the difference from $\overline U$ would be nonempty and meager, contradicting the Baire theorem for the locally compact Hausdorff group $K$. If $U$ is nonempty, the dense right translates of any one point of $U$ thus lie in $\overline U$, so $U$ is dense. Consequently $E$ is either meager or comeager.

The map $k\mapsto kx$ on $K$ is Borel and constant on right $H$-cosets. Apply the preceding conclusion to inverse images of a countable Borel family separating points of $X$. On a common comeager set all these memberships are constant, so the orbit map is constant there. For any $k\in K$, choose $p$ so that both $p$ and $pk$ lie in this set, possible by the Baire theorem and the homeomorphism of right translation. Then $px=(pk)x$ and cancellation gives $kx=x$. This proves $H=K$.

The quotient $Q=G/H$ is now locally compact, second-countable and Hausdorff. The quotient map $q:G\to Q$ is continuous, open and surjective. A set $B\subseteq Q$ whose inverse image is Borel is itself Borel. In fact $B$ and its complement are images of the two Borel preimages. The images are analytic, as $G$ is a countable union of compact metrizable subspaces and the restriction of $q$ to each has analytic images of Borel sets. A set and its complement both analytic are Borel. Thus the map $\phi:Q\to X$ given by $gH\mapsto gx$ is Borel since its composite with $q$ is Borel. It is injective, so each restriction to a compact piece of a countable compact cover of $Q$ is a Borel injection of a standard Borel space with Borel image. The union of these images is the orbit $Gx$, which is Borel.

When $H$ is cofinite, push the invariant quotient probability forward by $\phi$ to obtain $\rho$. Equivariance of $\phi$ gives invariance of $\rho$, and the Borel orbit $Gx$ has $\rho$-measure one.

### Applying the determining set

Let $m$ be left Haar measure on $G$. It is nonzero and $\sigma$-finite by local compactness and second countability. For each $g$, we have $gx\in S$ for $\nu$-almost every $x$. Joint measurability and Fubini give $gx\in S$ for $m$-almost every $g$ for $\nu$-almost every $x$. Choose such an $x$ with cofinite $G_x$ and form its invariant orbit probability $\rho$.

For any $y=h x$ on this orbit, $gy=(gh)x$ lies in $S$ for $m$-almost every $g$, because right translation preserves Haar null sets. Since $\rho$ is concentrated on the orbit, Fubini in the other order gives $gy\in S$ for $\rho$-almost every $y$ for $m$-almost every $g$. Choose one such $g$. Invariance of $\rho$ gives $\rho(S)=1$, so the determining property of $S$ implies $\rho=\nu$. Hence $\nu(Gx)=1$.

## Lean statements

`OMA.S_mo_141131.main` states the conclusion, using `IsCofinite` for the quotient probability condition. In `OMA.Mo141131`, `measure_averages` and `generic_full_set` construct $S$, `measurable_action_closed_stabilizer` proves closedness, `invariant_orbit_measure` gives the orbit probability, and `haar_almost_everywhere_swap` and `measure_orbit_full_of_haar` give the two uses of Fubini. `OMA.solution` combines them. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-141131/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-141131/proof.lean)
