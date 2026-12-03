# A bounded metric counterexample to identifying an ultrapower with its iterate

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/426077) (2022).

**Counterexample.** For every ultrafilter $D$ on $\mathbb N$ containing all cofinite sets, one fixed metric space $X$ of diameter $4$ has no distance-preserving bijection $(X^D)^D\to X^D$. The metric ultrapowers use the ultralimit distance and identify sequences at distance zero.

## Proof

### A metric with distinguishable test points

Start with points $x_{i,j}$ indexed by $\mathbb N^2$. For every subset $S\subseteq\mathbb N^2$, add a point $t_S$. Give it distance $3$ from $x_{i,j}$ exactly when $(i,j)\in S$. To distinguish the $t_S$ from each other, attach a private set of points to each one. The distance from an attached point to its own $t_S$ is $2$. All other distances between distinct points are $4$. This is a metric, since all its nonzero distances range from $2$ to $4$. Lean checks the finite distance cases, including that distance $2$ occurs exactly for attaching pairs and distance $3$ exactly for the specified pairs of a test point and an indexed point.

Well-order the subsets. For a subset $S$, let $L_S$ be the disjoint union of a singleton and all attached sets at earlier subsets. As in the checked construction, take the attached set at $S$ to consist of all sequences of subsets of the set of sequences in $L_S$. Put $\kappa_S=\max(\aleph_0,|L_S|^{\aleph_0})$. The size $\lambda_S$ of the attached set is $2^{\kappa_S}$, using $\aleph_0\cdot\kappa_S=\kappa_S$. Also $\lambda_S^{\aleph_0}=\lambda_S$. For the earlier sets and the singleton together, the number of sequences is $|L_S|^{\aleph_0}\le\kappa_S$, and $\lambda_S>\kappa_S$.

Since only finitely many distances occur, an ultrapower distance equals the value that holds on an ultrafilter-large set of indices. Both a single and a double ultrapower are represented by sequences over countable index sets. For the double ultrapower the index set is $\mathbb N^2$, and a set is large if for $D$-almost every first index its section is large for $D$.

In either ultrapower the constant point $t_S$ has exactly $\lambda_S$ points at distance $2$. The constant attached points give the lower bound and countable sequences of attached points give the upper bound. Moreover it is the only point with that count. For a represented point, on a large set of indices either it equals $t_S$, is a $t_T$ with $T$ later in the well-order, or is neither. In the later case, each coordinate offers at least $\lambda_S^+$ choices of attached points because its $L_T$ includes the attached set at $S$. This yields at least $\lambda_S^+$ distinct neighbors by using a list of that length at each coordinate and taking sequences indexed by the same list position. In the last case, at each coordinate the neighbors inject into $L_S$. Earlier test points have their own attached sets, an attached point has one such neighbor, and the indexed points have none. This bounds the number of neighbors by $|L_S|^{\aleph_0}\le\kappa_S$. In these counts a representative can be filled arbitrarily off a large set without changing its ultrapower point. Thus an isometry between the two ultrapowers has to match each constant test point to the constant for the same $S$.

### A distance pattern that cannot occur in the single ultrapower

In the double ultrapower, take the point represented by $(i,j)\mapsto x_{i,j}$. A putative image in the single ultrapower must have the form $n\mapsto x_{u(n),v(n)}$ on a large set, as is detected by distance $3$ to $t_{\mathbb N^2}$. Equality of distances to every $t_S$ gives
$$
\{n:(u(n),v(n))\in S\}\in D
\quad\Longleftrightarrow\quad
\{i:\{j:(i,j)\in S\}\in D\}\in D.
$$
Applying this to sets depending only on the first coordinate shows that the image ultrafilter of $D$ under $u$ is $D$ itself. This implies $u(n)=n$ on a large set. To prove it, color $\mathbb N$ with three colors so that $n$ and $u(n)$ have different colors whenever they differ. Every finite induced subgraph of these pairs has at most as many edges as vertices, also in every induced subgraph of it. It is therefore 2-degenerate and 3-colorable. Compactness gives a coloring of the countable graph. The unique large color class has a large inverse image under $u$, and their intersection consists of fixed points.

Now take $S=\{(i,v(i)):i\in\mathbb N\}$. Its inverse image under $(u,v)$ is large, because it contains the fixed-point set of $u$. Its sections are singletons, which are outside the nonprincipal ultrafilter. Thus the right-hand side of the equivalence fails. This contradiction proves the claim.

## Lean statements

- `OMA.S_mo_426077.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-426077/statement.lean).
- `OMA.disproof` refutes that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-426077/proof.lean).
