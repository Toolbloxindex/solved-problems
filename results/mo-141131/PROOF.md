# Ergodicity with cofinite stabilizers forces concentration on one orbit

Let a locally compact second-countable group $G$ act measurably on a standard probability space $(X,\nu)$, preserving $\nu$. Assume that for $\nu$-almost every $x$, the stabilizer quotient $G/G_x$ carries an invariant probability measure. If $\nu$ is ergodic, then one $G$-orbit has full $\nu$-measure. The official LeftToSolve checker verified the argument in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/141131)

## A set that determines the invariant measure

Fix a measurable set $A$. In $L^2(\nu)$, consider the closure of the convex hull of all translates of its indicator. The action preserves this closed convex set and its norm. The unique element of smallest norm is invariant, since translating it gives another minimizer. Ergodicity makes it a constant, and its integral shows that the constant is $\nu(A)$. Thus there are convex combinations of translates converging to this constant in $L^2$, and a subsequence converging almost everywhere. Each combination is represented pointwise by a measurable function between zero and one and integrates to $\rho(A)$ under every invariant probability measure $\rho$.

Do this on a countable generating family closed under finite intersection. Let $S$ be the common full-measure set where all the chosen subsequences converge to their respective constants. For any invariant probability $\rho$ assigning full measure to $S$, dominated convergence gives $\rho(A)=\nu(A)$ for every set in the generating family. Thus $\rho=\nu$.

## Transfer the determining set to an orbit

By invariance of $\nu$ and Fubini with Haar measure on $G$, for $\nu$-almost every $x$ the points $gx$ belong to $S$ for Haar-almost every $g$. Here Haar measure is sigma-finite by local compactness and second countability. Choose such an $x$ whose stabilizer quotient carries an invariant probability. Its pushforward to $X$ under $gG_x\mapsto gx$ is an invariant probability $\rho$ concentrated on the orbit of $x$.

For every $y$ on that orbit the same Haar-almost-everywhere conclusion holds: write $y=h x$ and use invariance of Haar null sets under right translation by $h$. Integrating first over the orbit with $\rho$ and then over a finite positive Haar-measure set of group elements gives $\rho(S)=1$, since each group element preserves $\rho$. The determining property of $S$ now gives $\rho=\nu$. Thus the orbit of $x$ has full $\nu$-measure.
