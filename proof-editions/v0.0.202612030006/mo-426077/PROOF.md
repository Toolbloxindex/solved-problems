# A bounded metric space distinguishes one ultrapower from two

For every nonprincipal ultrafilter $D$ on $\mathbb N$, the same bounded metric space construction gives an ultrapower by $D$ that is not isometric to its iterated ultrapower by $D$.

## A metric with distinguishable test points

Start with points $x_{i,j}$ indexed by $\mathbb N^2$. For every subset $S\subseteq\mathbb N^2$, add a point $t_S$. Give it distance $3$ from $x_{i,j}$ exactly when $(i,j)\in S$. To distinguish the $t_S$ from each other, attach a private set of points to each one. The distance from an attached point to its own $t_S$ is $2$. All other distances between distinct points are $4$. This is a metric, since all its nonzero distances range from $2$ to $4$.

Well-order the subsets. For each $S$, choose an infinite cardinal $\kappa_S$ of the form $2^\mu$ that is strictly larger than all previous sizes of attached sets, and attach $\lambda_S=2^{\kappa_S}$ points to $t_S$. For example take $\mu$ to be the larger of $\aleph_0$ and the supremum of all previous sizes. The inequalities and the identity $\lambda_S^{\aleph_0}=\lambda_S$ follow from cardinal arithmetic. We also have $\kappa_S^{\aleph_0}=\kappa_S$.

Since only finitely many distances occur, an ultrapower distance equals the value that holds on an ultrafilter-large set of indices. Both a single and a double ultrapower are represented by sequences over countable index sets. For the double ultrapower the index set is $\mathbb N^2$, and a set is large if for $D$-almost every first index its section is large for $D$.

In either ultrapower the constant point $t_S$ has exactly $\lambda_S$ points at distance $2$. The constant attached points give the lower bound and countable sequences of attached points give the upper bound. Moreover it is the only point with that count. For a represented point, on a large set of indices either it equals $t_S$, is a $t_T$ with $T$ later in the well-order, or is neither. In the later case, each coordinate offers at least $\lambda_S^+$ choices of attached points, yielding that many distinct neighbors in the ultrapower by choosing the same index in the list of choices at every coordinate. In the last case, each coordinate has at most $\kappa_S$ neighbors at distance $2$, including the points of earlier attachments and points of other types. Injectively labeling the neighbors at each coordinate bounds the ultrapower's neighbor count by $\kappa_S^{\aleph_0}=\kappa_S$. Thus an isometry between the two ultrapowers has to match each constant test point to the constant for the same $S$.

## A distance pattern that cannot occur in the single ultrapower

In the double ultrapower, take the point represented by $(i,j)\mapsto x_{i,j}$. A putative image in the single ultrapower must have the form $n\mapsto x_{u(n),v(n)}$ on a large set, as is detected by distance $3$ to $t_{\mathbb N^2}$. Equality of distances to every $t_S$ gives
$$
\{n:(u(n),v(n))\in S\}\in D
\quad\Longleftrightarrow\quad
\{i:\{j:(i,j)\in S\}\in D\}\in D.
$$
Applying this to sets depending only on the first coordinate shows that the image ultrafilter of $D$ under $u$ is $D$ itself. This implies $u(n)=n$ on a large set. To prove it, color $\mathbb N$ with three colors so that $n$ and $u(n)$ have different colors whenever they differ. Every finite induced subgraph of these pairs has at most as many edges as vertices, also in every induced subgraph of it. It is therefore 2-degenerate and 3-colorable. Compactness gives a coloring of the countable graph. The unique large color class has a large inverse image under $u$, and their intersection consists of fixed points.

Now take $S=\{(i,v(i)):i\in\mathbb N\}$. Its inverse image under $(u,v)$ is large, because it contains the fixed-point set of $u$. Its sections are singletons and have measure zero for the nonprincipal ultrafilter, so the right-hand side of the equivalence fails. This contradiction proves the claim.

[Source problem](https://mathoverflow.net/questions/426077)
