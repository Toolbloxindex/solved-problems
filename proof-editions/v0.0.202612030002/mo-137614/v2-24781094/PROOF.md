# A counterexample to the existence of CW structures on mapping path spaces

## Source and exact scope

The 2013 MathOverflow problem asks whether, for a cellular map $g:X\to Y$ between finite Hausdorff CW complexes, the space $L_g=\{(x,p):p(0)=g(x)\}$ admits a CW structure. Here $p:[0,1]\to Y$ is continuous, the path space carries the compact-open topology, and $L_g$ has its subspace topology from the product with $X$. Cellular means preserving each skeleton. The conclusion concerns a CW structure on the given topological space. [MathOverflow 137614](https://mathoverflow.net/questions/137614)

**Counterexample.** Take $X=\{*\}$, $Y=[0,1]$ and $g(*)=0$, with the point as a single vertex and the interval as two endpoint vertices and one open edge. The resulting $L_g$ admits no CW structure in its stated topology.

## Proof

### Continuous images in a CW complex

Let $f:M\to Z$ be a continuous map from a metric space to a Hausdorff CW complex. For each $a\in M$ there is a compact set $K\subseteq Z$ whose inverse image is a neighborhood of $a$. To prove this, suppose no such $K$ exists. A finite union of closed cells is compact because each closed cell is a continuous image of a closed disk. Hence, for each $n\ge0$, the ball about $a$ of radius $1/(n+1)$ contains a point $a_n$ whose image lies in an open cell distinct from the open cells containing $f(a)$ and the earlier images $f(a_0),\ldots,f(a_{n-1})$. Otherwise the closed cells corresponding to that finite list would give such a $K$.

The set $\{f(a_n):n\ge0\}$ meets each open cell in at most one point. By closure finiteness each closed cell meets only finitely many open cells, so its intersection with this set is finite and closed in that cell. The weak topology of a CW complex now makes the set closed in $Z$. Since $a_n\to a$, continuity places $f(a)$ in the set. That contradicts the choice to avoid its open cell.

### Small paths prevent a compact neighborhood

Put $I=[0,1]$. With the compact-open topology, $C(I,I)$ is metrized by the supremum distance, as $I$ is compact and its target is metric. Let $P=\{p\in C(I,I):p(0)=0\}$ and write $0_P$ for the constant zero path. No compact subset $K\subseteq C(I,I)$ can contain a neighborhood of $0_P$ in $P$. Indeed, if it did, it would contain a positive-radius ball in $P$, say of radius $\epsilon$. Set $d=\min(\epsilon/2,1)>0$ and consider
$$
p_n(t)=\min(d,d(n+1)t),\qquad t_n=\frac1{n+1}.
$$
Each path takes values in $I$, starts at zero and lies at supremum distance at most $d<\epsilon$ from $0_P$. Compactness would give a subsequence $p_{n_k}$ converging uniformly to some $p\in K$. Hence $p(0)=0$. But $t_{n_k}\to0$ and $p_{n_k}(t_{n_k})=d$ for every $k$. Uniform convergence and continuity of $p$ imply
$$
|p_{n_k}(t_{n_k})-p(0)|
\le \|p_{n_k}-p\|_\infty+|p(t_{n_k})-p(0)|\longrightarrow 0.
$$
This gives $p(0)=d$, a contradiction.

### The cellular example

The two interval vertices are $0$ and $1$. The characteristic map from the closed unit interval $[-1,1]$ sends $s$ to $(s+1)/2$, is a homeomorphism on the open edge, and attaches its boundary at the two vertices. Thus these are finite CW structures, and $g$ is cellular because its image is the vertex $0$. The continuous map $P\to L_g$ is $p\mapsto(*,p)$, and the continuous projection $L_g\to C(I,I)$ sends $(*,p)$ to $p$. If $L_g$ were a CW complex, the first part would give a compact subset of $L_g$ whose inverse image in $P$ is a neighborhood of $0_P$. Projecting this compact set to $C(I,I)$ would give the compact subset ruled out in the second part.

## Lean statements

`OMA.S_mo_137614.main` states the proposed existence of CW structures. `mo137614_compact_near_image` gives the compact-set lemma, `mo137614_no_compact_paths` rules out the path-space neighborhood, and `mo137614_counterexample` combines these with the finite CW structures. `OMA.disproof` refutes `main`. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-137614/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-137614/proof.lean)
