Direct covers upward. A **split** has at least two upper covers; a **join** has at least two lower covers. Let $R(P)$ be the set of ordered pairs $(s,t)$ of a split and a join with $s<t$ strictly. A **terminal join** is a join with no strictly higher join. Say it is **fed from a minimum** if there is a directed cover path from a minimal vertex to the join such that every vertex of the path except the join has exactly one upper cover in the whole poset. Write $p(x,y)$ for the probability that $x$ precedes $y$ in a uniform random linear extension and $\delta(P)=\max_{x\ne y}\min(p(x,y),p(y,x))$, with zero for an empty maximum.

**Theorem.** For a finite cover tree $P$, $\delta(P)>1/3$ in either of the following situations, or their order duals:

1. There are at least two terminal joins fed from minima.
2. $|R(P)|\ge2$ and all members of $R(P)$ have the same split.

In particular, $\delta(P)>1/3$ for every cover tree with exactly two strictly ordered split–join pairs. The shared-endpoint assertion allows arbitrarily many pairs, for example when one split has an outgoing arm to each of arbitrarily many joins. The theorem does not bound $\delta$ quantitatively away from $1/3$, or cover general trees with several splits below joins.

**Corollary.** Let $P$ be a finite non-chain cover forest and suppose every component either has at most two strict split–join pairs or satisfies one of the theorem's conditions (including its duals). Then $\delta(P)\ge1/3$, and equality holds exactly for
$$T,\qquad T\oplus C_k,\qquad C_k\oplus T,\qquad T\oplus C_k\oplus T\quad(k\ge1),$$
where $T=C_2\sqcup C_1$, $C_k$ is a $k$-element chain, $\sqcup$ is disjoint union and $\oplus$ is ordinal sum. Here and below $C_0$ denotes the empty chain. The corollary uses the preceding campaign proof for exactly one pair. The original source is Anish Gupta's Question 17 [G], which asks for the equality locus at all orders without a cover-graph restriction.
