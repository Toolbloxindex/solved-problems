# Balance above 1/3 for cover trees with at least two fed terminal joins or at least two strict split–join pairs all sharing one split, and their duals

## Result

Direct covers upward. A **split** has at least two upper covers; a **join** has at least two lower covers. Let $R(P)$ be the set of ordered pairs $(s,t)$ of a split and a join with $s<t$ strictly. A **terminal join** is a join with no strictly higher join. Say it is **fed from a minimum** if there is a directed cover path from a minimal vertex to the join such that every vertex of the path except the join has exactly one upper cover in the whole poset. Write $p(x,y)$ for the probability that $x$ precedes $y$ in a uniform random linear extension and $\delta(P)=\max_{x\ne y}\min(p(x,y),p(y,x))$, with zero for an empty maximum.

**Theorem.** For a finite cover tree $P$, $\delta(P)>1/3$ in either of the following situations, or their order duals:

1. There are at least two terminal joins fed from minima.
2. $|R(P)|\ge2$ and all members of $R(P)$ have the same split.

In particular, $\delta(P)>1/3$ for every cover tree with exactly two strictly ordered split–join pairs. The shared-endpoint assertion allows arbitrarily many pairs, for example when one split has an outgoing arm to each of arbitrarily many joins. The theorem does not bound $\delta$ quantitatively away from $1/3$, or cover general trees with several splits below joins.

**Corollary.** Let $P$ be a finite non-chain cover forest and suppose every component either has at most two strict split–join pairs or satisfies one of the theorem's conditions (including its duals). Then $\delta(P)\ge1/3$, and equality holds exactly for
$$T,\qquad T\oplus C_k,\qquad C_k\oplus T,\qquad T\oplus C_k\oplus T\quad(k\ge1),$$
where $T=C_2\sqcup C_1$, $C_k$ is a $k$-element chain, $\sqcup$ is disjoint union and $\oplus$ is ordinal sum. Here and below $C_0$ denotes the empty chain. The corollary uses the preceding campaign proof for exactly one pair. The original source is Anish Gupta's Question 17 [G], which asks for the equality locus at all orders without a cover-graph restriction.

## Source and scope

Anish Gupta’s Question 17 asks which finite non-chain posets have balance $1/3$. The forest corollary gives the equality types under its component hypotheses. Equality for unrestricted cover forests and for general posets remains open here. [Gupta, Question 17](https://arxiv.org/abs/2607.23926v2)

Gupta classifies equality through order 14 and proves attainment at all orders. Aigner classifies the width-two equality cases, and Ma’s series-parallel theorem supplies the zero-pair part of the corollary. Zaguia proves the forest bound with endpoints included. Ma’s modular-$N$ result gives strictness in its intersection with the stated positive-pair classes. The criteria here also admit examples outside that closure. [Gupta, Proposition 3](https://arxiv.org/abs/2607.23926v2) · [Aigner](https://doi.org/10.1007/BF00333131) · [Ma, CP77](https://doi.org/10.5281/zenodo.24484692) · [Zaguia, Theorem 6](https://arxiv.org/abs/1610.00809v3) · [Ma, CP80](https://doi.org/10.5281/zenodo.24511532)

## Proof

### 1. A two-rank rigidity rule

Write $D(x),U(x)$ for the strict downset and upset. Suppose $x$ and $c_1$ are incomparable, $D(x)\subseteq D(c_1)$, and $U(c_1)\setminus U(x)$ consists of the remaining ranks in a chain list beginning at $c_1$, except that a terminal block may be an autonomous $T$. Here *autonomous* means that every outside vertex relates uniformly (below, above or incomparable) to the whole block. In the $T$ case require at least two ordinary ranks before the block. Label the full list of ranks $1,\ldots,m$ and suppose $m\ge2$. All are incomparable to $x$.

In a uniform extension, the ordered positions of an autonomous block are independent of its internal extension, which is uniform: permuting its labels on those positions from one internal extension to another is bijective. Fix an internal order of $T$, if used, and let $q_i$ be the exact fraction of extensions with $i$ list ranks before $x$. The fractions do not depend on that fixed order. Zaguia's slot exchange [Z, §2] gives $q_{i-1}\ge q_i$: in slot $i$ swap $x$ with rank $i$. Nothing crossed can be below $x$ (its downset lies below $c_1$), or above rank $i$ (it would be above $x$ or a later list member). The other possible obstructions violate the original extension. This injection is strict for $q_0\ge q_1$ if $U(x)\setminus U(c_1)\ne\varnothing$, because with $z$ in this difference there exists an extension placing $x\prec z\prec c_1$, which the inverse swap cannot return. Indeed $z$ cannot be below $c_1$ (that would imply $x<c_1$), nor above it, and the added order on the three labels extends to the full poset. These arguments also give the one-rank inequality $p(x,c_1)\ge1/2$, strict with that private successor, when $U(c_1)\subseteq U(x)$.

Assume now $\delta(P)\le1/3$ and $p(x,c_1)\le1/3$. Then necessarily
$$q_0=q_1=1/3,\qquad p(x,c_2)=2/3.\tag{1}$$
Here $c_2$ is the actual second list member. To prove this, let $g_j=\sum_{i=0}^{j-1}q_i$. If $g_2\le1/3$, the later ordinary increments are at most $g_2/2\le1/6$, so no ordinary probability can cross the forbidden open interval. If the last block is $T$ following $j\ge2$ ordinary ranks, then the actual probabilities at its lower, isolated and upper labels are nondecreasing; the first is $g_j+q_j+q_{j+1}/3$ and the last is $g_j+q_j+q_{j+1}+2q_{j+2}/3$. This follows by averaging over the three internal orders, with each successive increment $(q_{j+1}+q_{j+2})/3<1/3$ since $q_0>0$. The step from $g_j\le1/3$ to the first actual probability is at most $(4/3)g_j/j\le2/9$. All three remain at most $1/3$, and the last step to $1$, namely $q_{j+2}/3+q_{j+3}$, is then at most $1/6$: the last probability is at least $(8/3)q_{j+2}$. Without a $T$ the terminal step to $1$ is also at most $1/6$. Either is impossible. Thus $g_2\ge2/3$; from $q_1\le q_0\le1/3$ follows (1). In particular a strict first swap forces $p(x,c_1)\ge2/3$ under $\delta(P)\le1/3$. This is an equality-focused form of the earlier campaign's terminal-block interpolation [U, §1].

We will use the following consequence of Ma's series-parallel classification [M, §3]. An autonomous forest of trees oriented away from their least vertices, in a poset of balance at most $1/3$, must be $C_k$ or $C_k\oplus T$. Its internal extension is uniform by the position bijection above, so its balance is at most $1/3$. Each such rooted tree is series-parallel by separating the branches above its root recursively. In the resulting ordinal-sum equality description, a nonfinal $T$ would give a vertex of the next block two lower covers, which is impossible. Dually the possibilities in an inward forest are $C_k$ and $T\oplus C_k$. In an inward forest choose the first vertex of the chain, or the lower member of the two-chain of the initial $T$. Its strict successors form an ordinary chain. For a non-singleton inward forest of size $h$, the **second vertex along this selected chain including its start** has expected rank $2$ in $C_h$, or $8/3$ (the upper label in $T$) in $T\oplus C_{h-3}$. Thus its expected rank divided by $h+1$ is at most $2/3$.

### 2. Two terminal joins

The strict upset of a terminal join $t$ is an autonomous outward forest. Every $z>t$ has a unique lower cover, on its path from $t$, since another would make $z$ a join. Thus any outside ancestor of a member of the upset must be at or below $t$, any successor is already inside, and other outside vertices are incomparable to the upset. Distinct terminal joins are incomparable and cannot have a common upper bound: their two directed paths to such a bound would first meet at a strictly higher join in the cover tree. If $a_i$ feeds $t_i$ from a minimum, the list beginning at $a_i$ and consisting of its own successors is the path to $t_i$ inclusive, then the autonomous outward upset. The two lists are disjoint. Each has two ordinary ranks before any terminal $T$, since it contains both $a_i$ and $t_i$. Assuming $\delta\le1/3$, the smaller of $p(a_1,a_2)$ and $p(a_2,a_1)$ is at most $1/3$, but the corresponding slot exchange is strict by the other minimum's nonempty private upset. This contradicts (1).

### 3. A single split below at least two joins

Assume all strict pairs have split $s$ and assume $\delta\le1/3$. Consider the joins strictly above $s$. These have the following path structure.

* Each such join $t$ has an incoming edge off its directed path from $s$. The component below that edge, after cutting the edge, is oriented toward its root at the lower end: the first reversal of any backward path would be a different split strictly below $t$. A minimum in this component therefore feeds $t$. Maximal joins above $s$ are terminal, so by §2 there is a unique maximal join $z$ above $s$.
* It follows that all joins above $s$ lie on the single directed path from $s$ to $z$. Below $z$ no spine vertex other than $s$ can have an off-spine upper cover, which would create another split below $z$. Let the joins on the spine be $t_1<\cdots<t_b=z$, with $b\ge2$. Let $A$ be the incoming forest at $s$, $U$ the outgoing forest at $s$ off the spine, $L_i$ the incoming forest at $t_i$ off the spine, and $D$ the outgoing forest at $z$. Then $U$ and each $L_i$ are nonempty. The incoming forests are oriented toward their roots, by the same backward-path argument. The outgoing forests are oriented away from their roots, since a first reversal would give a join above $s$ off the spine or a join above $z$. All these grafts are autonomous, by the unique paths through their attachment vertices. Thus their forms are as in §1.

For each $L_i$ let $a_i$ be the selected minimum from §1. If $|L_b|>1$, then for $i<b$ the private successor lists of $a_i,a_b$ are both nonempty chains: the former includes $t_i$ and the path up to but excluding $z$, and the latter is internal to $L_b$. The common upset begins at $z$. Both have empty downsets and strict first swaps when compared in either direction, contradicting (1). Hence $L_b=\{w\}$. Its upset is contained in $U(a_i)$ for each $i<b$. The strict one-rank swap gives $p(a_i,w)>1/2$, so $p(w,a_i)\le1/3$. Apply (1) in the opposite direction, using the private chain starting at $a_i$ and ending just below $z$, to get $p(w,c_2)=2/3$ for its second label.

For the remaining exact counts, sample independent uniform coordinates in $(0,1)$ conditional on the cover inequalities. Their relative order is uniform on the linear extensions because each order simplex has the same volume. At fixed $Z$ (coordinate of $z$), the coordinate of $w$ is independent of all others and uniform on $(0,Z)$, since $w<z$ is its only cover constraint. For $v<z$, with $V$ its coordinate, this gives $p(w,v)=\mathbb{E}[V/Z]$. Likewise at fixed coordinate $T_i$ of $t_i$, the graft $L_i$ is uniform in its order region in $(0,T_i)$ and independent of the remaining coordinates. Given an internal extension of $h$ vertices on such an interval, rank $j$ has mean $jT_i/(h+1)$ by uniform order statistics (the $h+1$ gaps have equal mean).

If $|L_i|>1$, the label $c_2$ lies in $L_i$. The expected-rank bound of §1 gives $p(w,c_2)\le (2/3)\mathbb{E}[T_i/Z]<2/3$. Thus each earlier graft $L_i$ is also a singleton, and for every $i<b$ we have
$$p(w,t_i)=\mathbb{E}[T_i/Z]=2/3.\tag{2}$$
The ratios in (2) are strictly increasing along the spine, so only one earlier join is possible: $b=2$. Write $t=t_1$, $L_1=\{\ell\}$, $L_2=\{w\}$, and use $S,H,Z$ for the coordinates of $s,t,z$.

If there are $r\ge1$ interior vertices between $s$ and $t$, their positions are the order statistics of $r$ uniforms in $(S,H)$ given $S,H,Z$. The highest has expected coordinate $S+\frac{r}{r+1}(H-S)>H/2$ at each such conditioning. It lies below $t$, so its comparison with $w$ has probability strictly between $(1/2)\mathbb{E}[H/Z]=1/3$ and $\mathbb{E}[H/Z]=2/3$. Thus there is no intermediate vertex on the path: $t$ covers $s$.

Suppose $A$ is nonempty and select its minimum $a$ as in §1. The private successors of $a$ relative to $\ell$ form the selected chain through $A$, then $s$, then $U$ with a possible autonomous terminal $T$. There are at least two ordinary ranks including $a$ and $s$. The upset of $\ell$ is contained in the upset of $a$, so the strict one-rank swap gives $p(\ell,a)\le1/3$ under our balance assumption. Applying (1) in the other direction forces $p(\ell,c_2)=2/3$. Conditional on $H$, $\ell$ is uniform on $(0,H)$ and independent of the other coordinates. If $|A|\ge2$ then $c_2$ is the second selected label in $A$, and the expected-rank bound gives $p(\ell,c_2)\le (2/3)\mathbb{E}[S/H]<2/3$. If $|A|=1$ then $c_2=s$; at fixed $H$, $S$ has density proportional to $S(1-S)^u$ on $(0,H)$, where $u=|U|\ge1$. The factors are the coordinate volume of $A$ below $S$ and of $U$ above $S$. The density proportional to $S$ alone gives mean $S/H=2/3$, and the strictly decreasing tilt $(1-S)^u$ strictly decreases this mean. (For a nondegenerate variable $X$ and positive decreasing $f$, $2\operatorname{Cov}(X,f(X))=\mathbb{E}[(X-X')(f(X)-f(X'))]$, with $X'$ an independent copy.) This also contradicts $p(\ell,c_2)=2/3$, so $A$ is empty.

Let $d\ge1$ be the number of edges from $t$ to $z$. At fixed $Z$, the density of $H$ is proportional on $(0,Z)$ to
$$H^2 (Z-H)^{d-1}\int_0^1(1-Hv)^u\,dv.$$
Indeed $\ell$ contributes $H$, integrating $S$ over $(0,H)$ with weight $(1-S)^u$ supplies the other $H$ and the displayed integral, and the $d-1$ ordinary interior ranks above $t$ yield $(Z-H)^{d-1}$ up to a constant. The volumes from $w,D$ depend only on $Z$. Without the decreasing tilt, $H/Z$ has beta density proportional to $x^2(1-x)^{d-1}$ and mean $3/(3+d)$. Thus if $d\ge2$, $\mathbb{E}[H/Z]\le3/5$, violating (2). If $d=1$, instead condition on $S,Z$; then $H$ has density proportional to $H$ on $(S,Z)$, so
$$\mathbb{E}[H/Z\mid S,Z]=\frac23\frac{1-(S/Z)^3}{1-(S/Z)^2}>\frac23.$$
This too violates (2). The contradictions prove the theorem. The continuous variables here only encode exact finite counts; no uniform restriction to a nonautonomous induced subposet is used.

### 4. Exactly two pairs and the equality locus

If two pairs share their split, apply §3; if they share their join, dualize. If the pairs are $(s_1,t_1),(s_2,t_2)$ with distinct endpoints in their respective roles, then neither join has another join above it (else there would be an extra pair or a shared split). Each has an incoming edge off the path from its own split. The component of the lower endpoint is inward rooted: any first reversal on a backward path would be a split below this join distinct from its own split, which is on the other side of the cut. Thus both terminal joins are fed from minima and §2 applies.

For the corollary, shuffling disjoint components preserves within-component comparison probabilities. The theorem excludes the indicated components with at least two pairs, and [U, Theorem] excludes components with one. A forest with no pairs is induced-$N$-free: in an induced $N$ with relations $a<t$, $s<t$, $s<z$, the two upward paths from $s$ diverge at a split on the $s$–$t$ path and the paths into $t$ meet at a join there; the split must be strictly below the join, or else $a<z$. Conversely a split below a join yields an induced $N$ using an off-path upper cover of the split and an off-path lower cover of the join (any extra relation would require a different undirected path). Such forests are series-parallel [M, §2]. By [M, §3] their non-chain equality posets are ordinal sums of singletons and copies of $T$. Adjacent copies of $T$ give a cover four-cycle, and an internal $T$ flanked by singletons gives two cover paths between its neighbors. Only the stated end placements remain. The three extensions of $T$ give balance $1/3$, and concatenation preserves this in the displayed ordinal sums.

The project’s [one-pair theorem (5 December 2026)](https://doi.org/10.5281/zenodo.24866713) supplies the one-pair step in the corollary. The project’s linear-forest (commit 5c2ed67), [finite-core](https://doi.org/10.5281/zenodo.24866116) and extremal-endpoint drafts are dated 5 December 2026. They are cited project antecedents.

## Verification

Written proof independently reviewed by AI. Human expert and Lean verification are pending. Exact finite checks support the unbounded theorem and certify the inherited eleven-case residual.

## References

- [G] Anish Gupta, [*Balance Constants, Majority Cycles, and the Gold Partition Conjecture through Fourteen Elements*](https://arxiv.org/abs/2607.23926v2), v2, 30 July 2026, Proposition 3 and Question 17 (problem and poser).
- [Z] Imed Zaguia, [*The 1/3–2/3 Conjecture for Ordered Sets whose Cover Graph is a Forest*](https://arxiv.org/abs/1610.00809v3), Order 36 (2019), §2 and Theorem 6.
- [M] Nanjie Ma, [*A sharp 8/21 balance gap for series-parallel posets*](https://doi.org/10.5281/zenodo.24484692), CP77, 23 November 2026, §§2–3.
- [U] Tomás Correia research project (statement author), [strict balance for a unique split–join pair](https://doi.org/10.5281/zenodo.24866713), 5 December 2026, Theorem and §1.

## Credits and license

Statement by the Tomás Correia research project. OpenAI Responses API (gpt-6.2-sol high) assisted source review, proof, code and exposition. OpenAI Codex performed the independent AI review and prepared this edition in separate sessions.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
