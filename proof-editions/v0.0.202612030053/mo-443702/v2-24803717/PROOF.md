# The minimum induced subtree cover number of $G(n,p)$ has order $pn^2/\log n$ for fixed $0<p<1$

## Source and exact scope

Shahrooz's problem asks how the minimum number of edge-disjoint induced trees needed to cover a random graph's edges depends on its size and edge probability. Its closing observation motivates a lower bound on the scale $pn^2/\log n$ by comparing the number of edges with the size of the largest induced tree. [MathOverflow problem](https://mathoverflow.net/questions/443702)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @leyanpan).

For a finite simple graph $G$, an induced tree is a vertex set $S$ for which the induced graph $G[S]$ is a tree. A partition here is a finite set of such vertex sets, with exactly one member containing both endpoints of each edge of $G$. The trees may share vertices, and isolated vertices need no coverage. The minimum size of a partition is denoted by $\operatorname{stc}(G)$. For an edgeless graph the empty partition satisfies both conditions, so $\operatorname{stc}(G)=0$. A graph with at least one edge needs at least one tree. Taking the two endpoints of each edge as a separate induced tree gives a partition of size $|E(G)|$. In $G(n,p)$ the vertex set is $\{0,\ldots,n-1\}$ and each unordered pair of distinct vertices is an edge independently with probability $p$. All logarithms are natural.

The theorem gives the order of growth in the fixed-probability case. Choose any edge probability strictly between zero and one and keep it fixed as the graph grows. The proposed scale estimates the minimum number of trees within constant factors with probability approaching one. The factors may depend on the chosen probability.

**Theorem.** For every real $p$ with $0<p<1$, there are real constants $c,C$ depending only on $p$, with $0<c\le C$, for which the following limit holds through integers $n\ge2$.
$$
\lim_{n\to\infty}
\Pr_{G\sim G(n,p)}\!\left(
c\,\frac{pn^2}{\log n}\le \operatorname{stc}(G)
\le C\,\frac{pn^2}{\log n}
\right)=1.
$$

## Proof

### Edges and nonedges between large sets

For disjoint vertex sets $A,B$ of the same size $s$, count the pairs in $A\times B$ that are edges, or count those that are nonedges. Call the chosen type the selected type. Each pair represents a distinct unordered pair of distinct vertices. Indeed, swapping the endpoints in an equality of unordered pairs would put a vertex in both $A$ and $B$. The same identification lets us count cross edges as edges of the whole graph, or as edges of $G[S]$ whenever $A,B\subseteq S$.

Write $r=p$ for edges and $r=1-p$ for nonedges. In either case $0<r<1$. Set
$$
a=-\tfrac12\log(1-r/2),\qquad
\delta=\frac{a}{\log 2},\qquad K=\frac4a.
$$
Since $0<1-r/2<1$, all three constants are positive, and $1-r/2=e^{-2a}$.

First consider a set $U$ of $m$ distinct unordered pairs with distinct endpoints. For any $T\subseteq U$, the event that the selected pairs in $U$ are exactly $T$ has probability at most $r^{|T|}(1-r)^{m-|T|}$. To obtain this bound, Lean uses the product-measure construction of the binomial random graph. On each nondiagonal coordinate the two possible edge statuses have masses $p$ and $1-p$. A prescribed graph pattern lies in the product event fixing those coordinates, whose measure is the product of their masses.

The event of fewer than $\delta m$ selected pairs is covered by the patterns with $|T|<\delta m$. For any such $T$, $2^{|T|}\le e^{am}$ because $\delta\log 2=a$. Thus
$$
r^{|T|}(1-r)^{m-|T|}
\le e^{am}(r/2)^{|T|}(1-r)^{m-|T|}.
$$
Take the union bound and extend the sum of the nonnegative weights on the right to all subsets of $U$. Grouping by $|T|$ gives the binomial expansion, so the resulting bound is
$$
e^{am}(r/2+1-r)^m=e^{am}(1-r/2)^m=e^{-am}.
$$

Apply this with the $m=s^2$ pairs across $A,B$. For each $s$ there are at most $\binom{n}{s}^{2}\le n^{2s}$ ordered choices of the two sets, since an $s$-element subset can be listed in increasing order as a sequence of $s$ vertices. If $n\ge2$ and $s\ge K\log n$, then $s\ge1$ and $as\ge4\log n$. The union bound at this size is at most
$$
n^{2s}e^{-as^2}
=\exp(2s\log n-as^2)
\le \exp(-2s\log n)
\le n^{-2}.
$$
Summing over the sizes $s=0,\ldots,n$, with no contribution from sizes below the threshold, gives a failure probability at most $(n+1)/n^2\le 2/n$. Thus for the chosen type, with failure probability at most $2/n$, every disjoint pair of equal-sized sets of size $s\ge K\log n$ has at least $\delta s^2$ selected pairs. Lean calls this property `DenseRects`.

### Lower bound from edges between large sets

Use the constants $\delta,K$ for edges and suppose the density property holds. Any vertex set of size $t$ contains disjoint subsets of size $\lfloor t/2\rfloor$ each, since after choosing the first subset at least that many vertices remain. If $t\ge3$, then $s=\lfloor t/2\rfloor\ge t/3$: writing $t=2s$ or $2s+1$, one has $s\ge1$.

Let $L=\log n$ and assume $L\ge1$. Put $B_0=3K+9/\delta+3$. If an induced tree had $t>B_0 L$ vertices, its two subsets of size $s=\lfloor t/2\rfloor$ would satisfy $s\ge t/3>K L$, and $t>9/\delta$. There would be at least $\delta s^2\ge\delta t^2/9>t$ edges between the two subsets, all belonging to the induced tree. This contradicts the finite-tree identity that a tree on $t$ vertices has $t-1$ edges. Hence each induced tree has at most $B_0 L$ vertices and at most $B_0 L$ edges.

For the whole graph, take $n$ sufficiently large that $n\ge3$ and $L\ge\max(1,6K)$. The exponential series bound $e^x\ge x^j/j!$ for $x\ge0$ gives $n=e^L\ge L^2/2\ge3K L$ at $j=2$. The two subsets of the whole vertex set of size $\lfloor n/2\rfloor$ therefore meet the threshold $K L$. Their cross edges give $|E(G)|\ge\delta n^2/9$.

A partition exists by the star construction below, applied to the proper coloring that gives each vertex a distinct color. The infimum of a nonempty set of natural numbers belongs to the set, so a partition with $\operatorname{stc}(G)$ members exists. The size of the union of its edge sets is at most the sum of their sizes. Thus
$$
\frac{\delta}{9B_0} n^2 \le \operatorname{stc}(G)L .
$$

### Upper bound from nonedges between large sets

Now use the density property for nonedges, with its own constants $\delta',K'$. For the independent-set argument write $k=K'L$ and choose $\theta=\min(\delta'/3,1/2)$, so $0<\theta<1$ and $3\theta\le\delta'$.

For any integer $\ell\ge0$, a set $S$ satisfying $3(k+1)\le\theta^\ell |S|$ contains an independent set of size $\ell$. This follows by induction. At $\ell=0$ take the empty set. At a positive $\ell$, the size assumption implies $|S|\ge3(k+1)\ge3$ because $k\ge0$ and $\theta^\ell\le1$. Choose disjoint $A,B\subseteq S$ of size $s=\lfloor |S|/2\rfloor\ge |S|/3$. In particular $s\ge k$ and $s>0$. By the density property there are at least $\delta's^2$ nonadjacent pairs across $A,B$. Averaging over the first endpoint gives some $v\in A$ with a set $T$ of at least $\delta's\ge\theta|S|$ nonneighbors in $B$. Now $\theta^{\ell-1}|T|\ge\theta^\ell |S|\ge3(k+1)$, so the induction hypothesis supplies $\ell-1$ independent vertices in $T$. Adding $v$ gives the required set because $A,B$ are disjoint and every vertex of $T$ is nonadjacent to $v$.

Set
$$
\eta=\frac{1}{-2\log\theta},\qquad \ell=\lfloor\eta L\rfloor .
$$
For sufficiently large $n$, $L\ge1$, $\eta L\ge2$, and $L\ge144(K'+1)\eta$. The floor bounds give $1\le\ell\le\eta L\le2\ell$. Because $\log\theta<0$ and $\eta\log\theta=-1/2$, we have $\theta^\ell\ge e^{-L/2}$. The bound for the exponential series at $x=L/2$ and $j=3$ also gives
$$
3(K'L+1)\eta L
\le 3(K'+1)\eta L^2
\le \frac{(L/2)^3}{6}
\le e^{L/2}.
$$
If $|S|>\lfloor n/\ell\rfloor$, then $|S|\ell>n$. Consequently
$$
3(k+1)\eta L \le e^{L/2}
= e^{-L/2} n
\le \theta^\ell |S|\eta L.
$$
Cancel $\eta L>0$ to apply the independent-set argument. The thresholds used here and in the lower bound hold eventually because $\log n\to\infty$.

Greedily remove independent sets of size $\ell$ while more than $\lfloor n/\ell\rfloor$ vertices remain. Give each removed set its own color, and give each remaining vertex a fresh color. The argument above ensures that each removal is possible, and $\ell>0$ ensures termination. There are at most $\lfloor n/\ell\rfloor$ removals and at most that many remaining vertices. The coloring is proper because every color class is independent.

For any proper coloring with $q$ colors, form one vertex set for each vertex $v$ and each color $i$, consisting of $v$ and all neighbors of $v$ that are later than $v$ in vertex order and have color $i$. The leaves have no edges among themselves by properness. The induced graph is a star, which is a tree also when it consists of $v$ alone. For an edge $uv$ with $u<v$, both endpoints occur in the star centered at $u$ for the color of $v$. Any star containing the edge must have one endpoint as its center, since two leaves are nonadjacent. Its center must be $u$ since leaves come later, and the color must be that of $v$. Taking the set of all these stars therefore gives a partition of size at most $nq$.

In the coloring just constructed, $q\le2\lfloor n/\ell\rfloor$. Hence
$$
\operatorname{stc}(G)\,\eta L
\le n\cdot 2\lfloor n/\ell\rfloor\cdot 2\ell
\le 4n^2.
$$
In particular the upper bound is $\operatorname{stc}(G)L\le U n^2$ with $U=4/\eta$.

### Combining the bounds

For the fixed $p$, set $c=\delta/(9B_0)$ from the edge argument and $C=\max(c,U/p)$ from the upper bound. These satisfy $0<c\le C$, and $U\le Cp$. Whenever both density properties hold and $n$ is sufficiently large, $p\le1$ and $L>0$ give the theorem's lower bound, and $U\le Cp$ gives its upper bound. The event in the theorem can fail only if at least one of the two density properties fails, so its failure probability is at most $2/n+2/n=4/n$ by subadditivity. The event $E_n$ in the theorem and its complement cover the whole sample space, so $1\le\Pr(E_n)+\Pr(E_n^c)$ by subadditivity. Thus $1-4/n\le\Pr(E_n)\le1$ for all sufficiently large $n$, which gives the claimed limit.

Lean's `norm_num` verifies the real inequalities $0<2$, $1\le 2$, $0<3$, $0<4$, $0<9$, $0<1/2$, $1/2<1$, and $-2<0$. The finite sums over patterns and sizes are bounded symbolically for arbitrary $n$.

## Lean statements

- `OMA.S_mo_443702.TreePartition` defines the induced trees and the unique coverage condition for each edge. `OMA.S_mo_443702.stc` takes the infimum of the attainable partition sizes. `OMA.S_mo_443702.main` states the probability limit for each fixed interior edge probability. [Lean statement](statement.lean)
- In namespace `OMA.Mo443702`, `rectPairs` filters cross pairs for edges or nonedges, and `DenseRects` gives a lower bound on their count for disjoint sets of equal size at or above the size threshold. `edgeRate` gives the probability of the selected type, and `selectedEdges` filters a set of unordered pairs for that type. `pattern_bound` bounds a prescribed pattern, `sparse_bound` sums the weighted pattern bounds, and `rect_sparse_bound` applies that estimate to cross pairs. `count_times_tail` bounds the union estimate at one size, and `rectangles_whp` gives the simultaneous estimate for a chosen type.
- In the same namespace, `split_halves` supplies the two equal-sized subsets. `rect_induced_bound` and `rect_full_bound` compare cross edges with the edges in the induced graph and the full graph, respectively. `trees_small` bounds the size of an induced tree, `edgeFinset_le_partition` bounds the aggregate coverage, and `stc_log_lower` gives the deterministic lower bound.
- `rect_fiber` finds a vertex with enough cross nonneighbors, `indep_large` builds an independent set, and `coloring_from_indep` gives the coloring from these independent sets. `starVertices` and `starVertices_mem` describe the star vertex sets, `starVertices_tree` proves that they induce trees, and `star_partition` and `stc_coloring` give the partition and its size bound. `stc_log_upper` combines these results.
- `OMA.solution` proves the type of `OMA.S_mo_443702.main` by applying both density estimates and combining the deterministic bounds. [Lean proof](proof.lean)
