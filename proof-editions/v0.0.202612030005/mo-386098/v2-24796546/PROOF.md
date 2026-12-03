# Enlarging a closed nowhere dense set inside a closed copy of complete Erdős space

## Source and exact scope

The [2021 MathOverflow problem](https://mathoverflow.net/questions/386098) asks whether a closed nowhere dense subset of complete Erdős space sits inside a closed nowhere dense copy of the whole space in which the original subset remains nowhere dense. Here
$$
E=\{x\in\ell^2(\mathbb N,\mathbb R):x_i\notin\mathbb Q\text{ for every }i\}
$$
has its $\ell^2$ topology, and nowhere density of the original set inside the enlargement uses the subspace topology.

**Theorem.** For every closed nowhere dense $X\subseteq E$, there is a closed nowhere dense $Y\subseteq E$ with $X\subseteq Y$, with $X$ nowhere dense in $Y$, and with $Y$ homeomorphic to $E$.

## Proof outline

The complete argument, including the construction and matching of the countable subdivisions, is in the checked Lean proof.

### Choosing the enlargement

Use the graph coordinates $(x,H(x))$ with $H(x)=\sum_i x_i^2$ and the product topology on the coordinate sequence before adjoining $H$. Coordinatewise convergence together with convergence of $H$ to the height of the coordinate limit is equivalent to norm convergence. This follows by controlling a finite head of the sum of squares and then bounding both tails by their total norms minus the finite head. A countable basis is formed by finitely many rational open intervals on coordinates, together with a rational open interval on $H$. The coordinate restrictions are clopen in the product of irrational lines.

Use a countable enumeration of these basic sets. At a finite stage keep a finite list of open cuts and a closed nowhere dense set of reserved points, both the reserve and $X$ avoiding all cuts. The cuts impose finitely many rational coordinate inequalities and an upper height bound. A point outside the current cuts can be shifted in an unused coordinate so that its height increases slightly and the old inequalities on its specified coordinates stay fixed. A cut whose height bound was met only by equality is then missed on an open neighborhood. This makes the interior of the allowed region dense in that region, and also lets any viable coordinate cylinder with a height upper bound acquire a point in a smaller height band.

When a basic band meets the interior of the allowed region, reserve a nonempty closed nowhere dense set there, away from $X$. Such a reserve is made by varying one irrational coordinate by increasing rational increments approaching a rational limit in that coordinate, while staying in a small ball. The missing rational limit makes the range locally finite in the space of irrational sequences. It is closed with empty interior because the points are locally isolated in the range and the ambient space has no isolated points. After reserving these points, choose an open cut in the current basic set away from $X$ and the finitely many reserved sets. Their finite union is closed nowhere dense, so this is possible for every nonempty basic set.

The intersection of the closed allowed regions is $Y$. It contains $X$ and every reserve, and the cuts meet every nonempty basic set, so $Y$ is nowhere dense in $E$. Each basic set meeting $Y$ contains a reserve disjoint from $X$, proving relative nowhere density. The construction also gives this stronger property for both $Y$ and $E$: in any open coordinate neighborhood, if there is a point below height $b$, then for each $a<b$ there is an entire reserve with heights in $(a,b)$ in that neighborhood.

### Matching subdivisions

For either closed set, assign to each nonempty coordinate cell the infimum of heights on its intersection with the set. Subdivide the cell into disjoint clopen pieces. At level $n$ classify a child's height infimum by its increase from the parent infimum in intervals of width $2^{-n}$. The reserves give infinitely many pieces in each interval: around the increasing sequence of one-coordinate values tending to a missing rational, take disjoint locally finite rational strips. Within each strip use the height-band property and choose a clopen piece whose infimum lies in the prescribed interval. Use a countable clopen basis to partition the remaining points without disturbing these reserved pieces. The subdivisions also make the first $n+1$ coordinates range over shrinking closed intervals avoiding the first $n+1$ rationals, and require finite partial sums of squares above the parent infimum minus $2^{-n}$.

Match the subdivisions of $Y$ and $E$ interval by interval, which is possible because each corresponding collection of pieces is countably infinite. A point determines a unique chain of cells. Along matched chains, the difference of the two height infima changes by at most $2^{-n}$ at level $n$, hence has a uniformly controlled limit. In the target chain the infima are increasing and bounded. Choose points with heights approaching these infima from above. Their shrinking coordinate intervals give an irrational coordinate limit, and the finite partial-sum requirements give the matching lower bound on its height. The total-height upper bound follows from the limiting finite partial sums. Thus coordinate and height convergence give a norm limit, belonging to the target by closedness. It is the unique point in that chain.

The same subdivisions define the inverse map by reversing the matching. Its coordinates and those of the forward map are continuous by the shrinking clopen cells. The height change is continuous because the successive differences of infima are constant on the current cell and converge uniformly by the geometric error bound. Continuity in the graph coordinates is continuity in the norm topology. This yields the required homeomorphism.

## Lean statements

OMA.S_mo_386098.main states the four enlargement properties and the homeomorphism to complete Erdős space. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-386098/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-386098/proof.lean)
