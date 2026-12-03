# A counterexample to high-probability distance comparisons with fixed constants between independent giant components

## Source and exact scope

[Michał Kotowski's MathOverflow problem (2013)](https://mathoverflow.net/questions/145386) asks for distance comparisons between the giant components of two independent $G(n,c/n)$ graphs, for fixed $c>1$. The formal event requires a unique largest component in each graph. It asks for maps in both directions, each satisfying
$$
C^{-1}d(x,y)-L\le d(f(x),f(y))\le C d(x,y)+L,
$$
where distances are shortest-path distances in the respective components. The same constants $C\ge1$ and $L\ge0$ must work in both directions. The maps may depend on the sampled pair. The event has probability zero by definition at the finitely many invalid indices for $c/n$.

**Counterexample.** The assertion that for every $c>1$ there exist $C,L$ as above for which the comparison event has probability tending to one is false. At $c=2^{20}$, for any fixed $C,L$ the probability is at most $1/2$ at arbitrarily large vertex counts.

## Proof

Fix $C,L$ and choose natural numbers $R>CL$, $S>C+L$, and $D=S+R+1$. Let $m\ge 2^{20}$ be a large integer, $b=m^{2D}$, $n=256b$ and $p=2^{20}/n$. A graph will be called degree-bounded when every degree is less than $m$. In such a graph a ball of radius $j$ contains at most $m^j$ vertices: start with the center and at each step allow a stay or a move to a neighbor, giving at most $m$ choices per step.

### The two graph properties used in the count

For $s$ distinct potential edges, the probability of at least $k$ of them being present is at most
$$
\binom{s}{k}p^k\le \frac{\exp(spt)}{t^k}\qquad(t>0).
$$
Indeed, a specified $k$-subset is present with probability $p^k$, and $\binom{s}{k}k!\le s^k$. Apply the bound by the exponential to the $k$th term $(spt)^k/k!$. In particular, with $s\le n$, $k=m$ and $t=2$, the probability of a vertex of degree at least $m$ is at most $\exp(2^{21})/2^m$. A union bound over vertices gives $n\exp(2^{21})/2^m$, which tends to zero as $m$ grows with $D$ fixed.

Use also the property that any two disjoint $b$-sets have a crossing edge. For a fixed disjoint pair the failure probability is $(1-p)^{b^2}\le\exp(-pb^2)=\exp(-16n)$. There are at most $4^n$ ordered pairs of subsets, so failure has probability at most $2^{-n}$, using $\exp(16)\ge17>8$.

In a graph $G$ with the crossing property, any union of components containing at least $b$ vertices has size greater than $n-b$, since otherwise its complement also contains $b$ vertices and there could be no crossing edge. If every component had size below $b$, a union obtained by adding components until reaching $b$ vertices would have size less than $2b$, impossible since $n=256b$. Thus any unique largest component $A$ has size greater than $n-b$.

For any vertex set $a$ of size at least $128b$, consider a graph $J$ containing every $G$-edge with both endpoints in $a$. Fewer than $b$ vertices of $a$ have $J$-degree below $64$. Otherwise take $b$ such vertices and remove them and all their $J$-neighbors from $a$. At most $65b$ vertices are removed, leaving at least $b$ vertices with no $J$-edges to the chosen set, contradicting the crossing property and the edge inclusion. At least $127b$ vertices therefore have degree at least $64$ in $J$. Their degree sum implies that $J$ has at least $64\cdot127b/2\ge4n$ edges.

### Counting the possible comparisons

Condition on the first sampled graph $H$. Consider a second graph $G$ for which the comparison event holds, both graphs are degree-bounded, and $G$ has the crossing property. For the map from the largest component $A$ of $G$ to the largest component of $H$, extend the map arbitrarily to a map $F$ of the whole vertex set. Write $a$ for the vertex set of $A$. Each fiber of $F|_a$ has size at most $m^R$: two vertices with the same image have distance at most $CL<R$ in $G[A]$, so the fiber lies in one radius-$R$ ball of $G$. On any edge within $a$, the images have distance at most $C+L<S$ in the target component, and hence at most $S$ in $H$.

For fixed $(a,F)$ satisfying that fiber bound, let $E$ be the set of unordered pairs of distinct vertices in $a$ whose images are within distance $S$ in $H$. For each of at most $n$ first endpoints there are at most $m^S$ image points and at most $m^R$ preimages of each. Thus $|E|\le nm^{S+R}$. The graph of $G$-edges in $E$ contains every $G$-edge inside $a$. Since $|a|>n-b\ge128b$, it has at least $4n$ edges by the preceding argument.

Set $t=m^D$. The edge probability bound gives at most $\exp(n)/t^{4n}$ for a fixed choice of $(a,F)$, since $|E|pt\le 2^{20}m^{S+R+D}\le m^{2D}\le n$. There are at most $2^nn^n$ such choices. The resulting union bound is
$$
\left(\frac{2n\exp(1)}{t^4}\right)^n
=\left(\frac{131072\exp(1)}{n}\right)^n
\le 2^{-n}.
$$
The equality uses $n=256t^2$. The inequality uses $n\ge2^{20}$ and $\exp(1)<3$. All these estimates are uniform in $H$, and independence lets us average over $H$ with the same bound.

For large $m$, each of the two degree failures has probability at most $1/8$, the crossing-property failure in $G$ has probability at most $1/8$, and the comparison event with all properties satisfied has probability at most $1/8$. The total is at most $1/2$. Lean checked the integer and rational inequalities in these cutoffs, including $4n\le64\cdot127b/2$ and $2^{-n}\le1/8$ for $n\ge3$. The sizes $n=256m^{2D}$ are arbitrarily large, so convergence to one fails.

## Lean statements

`OMA.S_mo_145386.main` states the universal high-probability comparison. `Mo145386.map_encodes` turns a comparison into the fiber bound and the $4n$ edge requirement. `Mo145386.map_slice_le` and `Mo145386.comparison_le` bound the conditional and unconditional probabilities. `OMA.disproof` takes $c=1048576$ and exhibits the arbitrarily large indices. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-145386/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-145386/proof.lean)
