# A stationary family of local successor bounds yields the singular successor bound

## Source and exact scope

[Seba Thei's MathOverflow problem (2025)](https://mathoverflow.net/questions/491586) asks for a proof of a Silver-type lemma about cofinal families of small subsets. For cardinals $\delta,\theta$, write $[\theta]^{<\delta}$ for the subsets of the initial ordinal of $\theta$ of size less than $\delta$. Its cofinality is the least size of a family cofinal under inclusion. Stationarity in $\mu$ refers to the order of ordinals below the initial ordinal of $\mu$: the stationary set must meet every closed unbounded subset of that order. The candidates in the hypothesis are the initial ordinals of the indicated cardinals.

**Theorem.** Let $\mu$ be singular with $\operatorname{cf}(\mu)>\aleph_0$, and let $\delta<\mu$ be regular. If
$$
\{\gamma<\mu:\ \gamma\text{ is a cardinal},\ \delta<\gamma,\
\operatorname{cof}([\gamma]^{<\delta},\subseteq)\le\gamma^+\}
$$
is stationary in $\mu$, then $\operatorname{cof}([\mu]^{<\delta},\subseteq)\le\mu^+$.

## Proof outline

The complete argument, including the club construction and the cardinal arithmetic in the recursive bounds, is in the checked Lean proof. Write $\kappa=\operatorname{cf}(\mu)$ and call a cardinal in the stationary set good.

### The bounded case and compression

If $\delta\le\kappa$, every member of $[\mu]^{<\delta}$ is bounded. The good cardinals are cofinal in $\mu$. Taking the union of a local cofinal family of size at most $\gamma^+$ over all good $\gamma$ gives a cofinal family of size at most $\mu$: there are at most $\mu$ choices, and $\gamma^+<\mu$ because $\mu$ is a limit cardinal.

Now assume $\kappa<\delta$. Intersect the good cardinals with a club in $\mu$ of size at most $\kappa$, obtaining a stationary set $S$ of size at most $\kappa$. For each $x\in S$, enumerate a local cofinal family of small subsets below $x$ by ordinals below $x^+$. For $a\in[\mu]^{<\delta}$ let $r_a(x)$ index a member covering $a\cap x$.

Fix $a$. The checked compression lemma gives a family $\mathcal B(a)$ of size at most $\mu$ that covers every $p\in[\mu]^{<\delta}$ for which $r_p(x)\le r_a(x)$ on a stationary subset of $S$. To construct it, inject the allowable indices up to $r_a(x)$ into $x$, since each such initial segment of $x^+$ has cardinality at most $x$. For $p$ with the prescribed comparison, the codes of $r_p(x)$ are then regressive on that stationary set. The regressive bound used here gives a cofinal subset on which the codes are bounded below some good $\gamma$. Indeed, if every bounded sublevel of a regressive map were bounded in $\mu$, take the successor of the supremum of each sublevel. These bounds are nondecreasing. Their club of closure points would miss the stationary domain. The closure points form a club since $\operatorname{cf}(\mu)>\aleph_0$.

For each good $\gamma$, use the local cofinality bound on small subsets of $S\times\gamma$, which has cardinality at most $\gamma$. Build the candidate members of $\mathcal B(a)$ by taking unions of the local sets decoded by a member of this family. Each union has size less than $\delta$, by regularity. At most $\gamma^+$ unions are needed for that $\gamma$, giving at most $\mu$ overall. For the selected cofinal subset of codes of $p$, the set of pairs has size at most $\kappa<\delta$ and is covered by one such local family member. Its decoded union contains $p$, since every point of $p$ lies below some selected $x$.

### A large family with small containment multiplicities

The other ingredient is a sequence $(A_i)_{i<\mu^+}$ of members of $[\mu]^{<\delta}$ with the property that each fixed $b\in[\mu]^{<\delta}$ contains $A_i$ for at most $\mu$ indices. The formal proof builds it from functions $F_i$ on a club $C\subseteq\mu$ of size at most $\kappa$. At coordinate $j\in C$, the values lie in an initial ordinal of regular cardinality
$$
\lambda_j=\big|\max(j,\delta)\big|^+,
$$
where $j$ and $\delta$ in the maximum are ordinals. Thus $\delta<\lambda_j<\mu$, and the disjoint union of the coordinate ranges has size at most $\mu$. The functions are eventually strictly increasing in $i$. They also have stationarily many limit points $b<\mu^+$ with a cofinal increasing $\delta$-sequence $E$ below $b$ along which the functions increase pointwise on a single tail of coordinates.

The latter property is obtained by constructing cofinal sequences with coded proper prefixes below their limit. The checked club argument starts on $\rho=\delta^{++}<\mu^+$. It chooses ladders of size at most $\delta$ at points of cofinality $\delta$ so that every club in $\rho$ contains one ladder. In the proof by contradiction, a decreasing sequence of $\delta^+$ clubs defeats the current ladders obtained by dropping each original ladder point to its club cut. For a ladder reaching a point along the club intersection, each cut stabilizes because it is a nonincreasing ordinal. The at most $\delta$ cuts stabilize by one common stage. A later club then puts the adapted ladder inside the club chosen to defeat it. To transfer to $\mu^+$, the proof uses increasing cofinal sequences of length $\rho$ at points of cofinality $\rho$. Passing to envelopes given by strict suprema of earlier values makes pairs of such sequences agree on a club of indices when they have the same supremum. The ladder on the agreement club yields sequences whose proper prefixes come from a family of at most $\mu^+$ sets. In an arbitrary test club in $\mu^+$, a recursion bounds the codes of already determined prefixes below the limit point it constructs. This gives the asserted stationarity of points with below-limit prefix codes.

In the recursion defining $F_i$, index the ordinals below $i$ by distinct ordinals below $\mu$. At coordinate $j$ dominate the earlier values whose indices are below $j$. For any selected index that is a prefix code, also dominate the supremum of the earlier values on that prefix. Regularity of $\lambda_j$ bounds these quantities, since the selected indices have cardinality below $\lambda_j$ and each prefix has size below $\delta$. Every fixed earlier value or prefix code is included on a tail. At a limit with the below-limit coding property, this supplies tail bounds for each proper prefix of a cofinal $\delta$-sequence. By regularity of $\delta$ and $|C|<\delta$, one can thin the sequence so that it increases pointwise on a common tail: first pass to a cofinal collection of prefix bounds using the same coordinate cutoff, then choose later indices beyond the bounds from all earlier chosen indices.

Any family of $\mu^+$ indices accumulates at a point of the stationary set just described. Thin the cofinal sequence and interleave it with indices from the given family. After each lower endpoint choose a family index above it, then choose a later upper endpoint, using cofinality of both sets below the limit. Eventual comparisons put their function values between those of the cofinal sequence. Pass to $\delta$ such comparisons with one common coordinate cutoff, using regularity and fewer than $\delta$ coordinates. Choose their intervals disjoint in increasing order. That coordinate then has at least $\delta$ different values on the given family. Encode the graph of $F_i$ as $A_i\subseteq\mu$ using the disjoint union of the coordinate ranges. Each graph has size at most $\kappa<\delta$. If one small $b$ contained the graphs on $\mu^+$ indices, it would contain at least $\delta$ different codes from one coordinate, a contradiction.

### Finishing with the compressed families

Take the union of $\mathcal B(A_i)$ over $i<\mu^+$. Its size is at most $\mu^+$. If some $p$ were not covered, then for every $i$ the inequality $r_p\le r_{A_i}$ could not hold on a stationary subset of $S$. A club disjoint from the set of such comparisons then shows that $r_{A_i}\le r_p$ holds on a stationary subset of $S$. Thus $\mathcal B(p)$ covers every $A_i$. But $\mathcal B(p)$ has at most $\mu$ members, each covering at most $\mu$ indices, and so cannot cover all $\mu^+$ indices. The union is cofinal.

## Lean statements

`OMA.S_mo_491586.main` states the cardinal bound. In namespace `Silver491586`, `bounded` handles $\delta\le\kappa$, `compress` proves the local-index compression, `thin_ladders` and `sparse_from_thin_ladders` construct the graph family, and `from_sparse` gives the cofinal family. `OMA.solution` combines the two cases. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030021/results/mo-491586/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030021/results/mo-491586/proof.lean)
